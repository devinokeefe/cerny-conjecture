module

public import Cerny.SelectorFinite

/-!
# Case B, Part 3.1. Selection from a local rank guarantee

Only equality of rank under appending and prepending through the
initial horizon is used. Neither a global price nor any comparison
with longer words is required in this module.
-/

@[expose] public section

noncomputable section

open Cerny.Selector

namespace DFA

universe u v

variable {ι : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ] (A : DFA ι σ)

theorem protected_of_no_loss {T : ℕ} {w : List ι}
    (h : ∀ v : List ι, v.length ≤ T → A.rank w ≤ A.rank (w ++ v)) :
    A.Protected (A.fullImage w) T := by
  intro v hv
  apply (A.card_act_eq_iff _ _).mp
  exact le_antisymm (A.card_act_le _ _)
    (by simpa only [rank, fullImage_append] using h v hv)

theorem compulsory_of_no_loss {δ : ℝ} {T : ℕ} {w : List ι}
    (hδ : 0 < δ) (hd : δ * Fintype.card σ ≤ (A.rank w : ℝ))
    (h : ∀ v : List ι, v.length ≤ T → A.rank w ≤ A.rank (v ++ w)) :
    ∃ C : Finset σ, C.card ≤ ⌈1 / δ⌉₊ ∧ A.Compulsory C T := by
  have h1 : (Fintype.card σ : ℝ) ≤ (A.rank w : ℝ) * (1 / δ) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hδ, mul_comm]
    exact hd
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / δ)) (Nat.cast_nonneg _))
  obtain ⟨y, hy, hcard⟩ := Finset.exists_card_fiber_le_of_card_le_mul
    (s := Finset.univ) (f := fun x => A.evalFrom x w) (n := ⌈1 / δ⌉₊)
    (A.fullImage_nonempty w) (by rw [Finset.card_univ]; exact_mod_cast h2)
  refine ⟨_, hcard, ?_⟩
  intro v hv
  have he := Finset.eq_of_subset_of_card_le (A.fullImage_append_subset v w) (h v hv)
  rw [← he, fullImage_append] at hy
  obtain ⟨x, hx, heq⟩ := A.mem_act.mp hy
  exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, hx⟩⟩

theorem no_loss_of_loss_lt_one {T : ℕ} {w : List ι} {c : ℝ} (hc : 0 ≤ c)
    (ht : c * (T : ℝ) < 1)
    (h : ∀ v : List ι, v.length ≤ T →
      (A.rank w : ℝ) - A.rank (w ++ v) ≤ c * v.length ∧
      (A.rank w : ℝ) - A.rank (v ++ w) ≤ c * v.length) :
    ∀ v : List ι, v.length ≤ T →
      A.rank w ≤ A.rank (w ++ v) ∧ A.rank w ≤ A.rank (v ++ w) := by
  intro v hv
  have hl := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) hc).trans_lt ht
  have hh (u : List ι) (hlo : (A.rank w : ℝ) - A.rank u ≤ c * v.length) :
      A.rank w ≤ A.rank u := by
    by_contra! hlt
    have hn : (A.rank u : ℝ) + 1 ≤ A.rank w := by
      exact_mod_cast (show A.rank u + 1 ≤ A.rank w from hlt)
    linarith only [hlo, hl, hn]
  exact ⟨hh _ (h v hv).1, hh _ (h v hv).2⟩

variable {n : ℕ} {δ β a : ℝ}

theorem exists_privateSelector_of_no_loss (D : DFA ι (Fin n))
    (hc : D.StronglyConnected) (hs : D.Synchronizing) (hclass : D.LargeCongruences β)
    (hδ : 0 < δ) (hβ : 0 < β) (ha : 0 < a) (hmax : 4096 ^ ⌈1 / δ⌉₊ * a < 1 / 100000)
    (hl₀ : 8 ≤ (n : ℝ) ^ a) (hl₁ : 32 < δ * (n : ℝ) ^ a)
    (hl₂ : 4 < δ * β * (n : ℝ) ^ a)
    {w : List ι} (hd : δ * n ≤ (D.rank w : ℝ))
    (h : ∀ v : List ι, v.length ≤ ⌊(n : ℝ) ^ (2 - a)⌋₊ →
      D.rank w ≤ D.rank (w ++ v) ∧ D.rank w ≤ D.rank (v ++ w)) :
    ∃ j : ℕ, j < ⌈1 / δ⌉₊ ∧ Nonempty (D.PrivateSelector β (4096 ^ j * a)) := by
  let θ (j : ℕ) : ℝ := 4096 ^ j * a
  let T (j : ℕ) := ⌊(n : ℝ) ^ (2 - θ j)⌋₊
  have h0 : T 0 = ⌊(n : ℝ) ^ (2 - a)⌋₊ := by simp [T, θ]
  obtain ⟨C, hsize, hcomp⟩ := D.compulsory_of_no_loss (T := T 0) (w := w) hδ
    (by rwa [Fintype.card_fin]) (fun v hv => (h v (h0 ▸ hv)).2)
  obtain ⟨j, _, hj, p, b, hb, hf⟩ := hcomp.select T hsize
  rw [zero_add] at hj
  refine ⟨j, hj, ?_⟩
  have hn : (1 : ℝ) ≤ n := by
    have hh := D.card_pos
    rw [Fintype.card_fin] at hh
    exact_mod_cast hh
  have hθ : a ≤ θ j := le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
  have ht : θ j < 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4096)
      hj.le) ha.le).trans_lt hmax
  have hm := Real.rpow_le_rpow_of_exponent_le hn hθ
  have hprot := D.protected_of_no_loss (T := T j) (w := w)
    (fun v hv => (h v (hv.trans (budget_mono hn hθ))).1)
  have hblen : b.length ≤ ⌊(n : ℝ) ^ (2 - 4096 * θ j)⌋₊ := by
    simpa only [T, θ, pow_succ', mul_assoc] using hb
  exact hf.privateSelector hblen hc hs hclass hprot hd hδ hβ (ha.le.trans hθ)
    ht.le (hl₀.trans hm) (hl₁.trans_le (mul_le_mul_of_nonneg_left hm hδ.le))
    (hl₂.trans_le (mul_le_mul_of_nonneg_left hm (mul_nonneg hδ.le hβ.le)))

end DFA
