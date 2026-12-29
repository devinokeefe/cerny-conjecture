module

public import Cerny.RecordsStopHinge

/-!
# Stopped product. Optimizing a stationary terminal

For each attainable transformation keep a shortest word. This reduces
the unrestricted stationary optimization to a finite one. The factor
four leaves enough slack to bound the terminal's own cost.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {p : Fin n → ℝ} {δ p₀ r ε : ℝ} {u w : List ι}

def objective (A : DFA ι (Fin n)) (δ p₀ : ℝ) (p : Fin n → ℝ) (w : List ι) :=
  (A.rank w : ℝ) - score A δ p w + 4 * (p₀ * w.length)

def Minimizes (A : DFA ι (Fin n)) (δ p₀ : ℝ) (p : Fin n → ℝ) (u : List ι) :=
  ∀ v : List ι, objective A δ p₀ p u ≤ objective A δ p₀ p v

theorem exists_min (A : DFA ι (Fin n)) (δ : ℝ) (hp : 0 ≤ p₀) (p : Fin n → ℝ) :
    ∃ u, Minimizes A δ p₀ p u := by
  classical
  let I := {f : Fin n → Fin n // ∃ u : List ι, ∀ x, A.evalFrom x u = f x}
  let i₀ : I := ⟨id, [], fun x => by simp⟩
  have hw (i : I) : ∃ u : List ι, (∀ x, A.evalFrom x u = i.val x) ∧
      ∀ v : List ι, (∀ x, A.evalFrom x v = i.val x) → u.length ≤ v.length := by
    have hex : ∃ t : ℕ, ∃ u : List ι, u.length = t ∧ ∀ x, A.evalFrom x u = i.val x := by
      obtain ⟨u, hu⟩ := i.property
      exact ⟨u.length, u, rfl, hu⟩
    obtain ⟨u, hu, he⟩ := Nat.find_spec hex
    exact ⟨u, he, fun v hv => hu.trans_le (Nat.find_min' hex ⟨v, rfl, hv⟩)⟩
  choose g hg hl using hw
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => objective A δ p₀ p (g i)) ⟨i₀, Finset.mem_univ _⟩
  refine ⟨g i, fun v => ?_⟩
  let j : I := ⟨fun x => A.evalFrom x v, v, fun _ => rfl⟩
  apply (hmin j (Finset.mem_univ _)).trans
  have he : ∀ x, A.evalFrom x (g j) = A.evalFrom x v := hg j
  have hrow : A.pushRow (g j) p = A.pushRow v p := by
    funext y
    simp only [DFA.pushRow_apply, he]
  have hrank : A.rank (g j) = A.rank v := by
    simp only [DFA.rank, DFA.fullImage, DFA.act, he]
  simp only [objective, score, hrow, hrank]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hl j v (fun _ => rfl))) hp) (by norm_num))

theorem Minimizes.gain (z : Minimizes A δ p₀ p u) (v : List ι) :
    score A δ p (v ++ u) ≤ score A δ p u + 4 * (p₀ * v.length) := by
  have h := z (v ++ u)
  have hr : (A.rank (v ++ u) : ℝ) ≤ A.rank u :=
    Nat.cast_le.mpr (Finset.card_le_card (A.fullImage_append_subset v u))
  rw [objective, objective, List.length_append, Nat.cast_add] at h
  linarith only [h, hr]

theorem total_deviation (hm : ∑ x, p x = r) (he : Excess A p B 1 p₀ ε) (u : List ι) :
    ∑ x ∈ A.fullImage u, |A.pushRow u p x - 1| ≤
      A.rank u - r + 2 * (p₀ * (u.length + (B : ℝ)) + ε) := by
  have hs (x : Fin n) : |A.pushRow u p x - 1| ≤
      1 - A.pushRow u p x + 2 * max (A.pushRow u p x - 1) 0 := by
    apply abs_le.mpr
    constructor <;> linarith only [le_max_left (A.pushRow u p x - 1) 0,
      le_max_right (A.pushRow u p x - 1) 0]
  apply (Finset.sum_le_sum (fun x _ => hs x)).trans
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, sum_push_image, hm, ← Finset.mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => le_max_right _ _)).trans (he u)

theorem Minimizes.bounds (z : Minimizes A δ p₀ p u)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) (hn : ∀ x, 0 ≤ p x)
    (hm : ∑ x, p x = A.rank w) (he : Excess A p B 1 p₀ ε)
    (hrank : ∀ v : List ι, (A.rank w : ℝ) - A.rank v ≤ p₀ * v.length) :
    p₀ * u.length ≤ 4 * (p₀ * w.length) + 2 * (p₀ * B + ε) ∧
    ∑ x ∈ A.fullImage u, |A.pushRow u p x - 1| ≤
      4 * (p₀ * w.length + p₀ * B + ε) := by
  have hv := z w
  unfold objective at hv
  have hbound : (A.rank u : ℝ) - A.rank w + 2 * (p₀ * u.length) ≤
      4 * (p₀ * w.length) + 2 * (p₀ * B + ε) := by
    linarith only [hv, score_ge A δ p w, score_le hd hu hn hm he u]
  constructor
  · linarith only [hbound, hrank u]
  · linarith only [hbound, total_deviation hm he u]

end Cerny.Rowan
