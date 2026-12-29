module

public import Cerny.RecordsTripleInput
public import Cerny.RecordsWeightSize
public import Cerny.RecordsStopInput

/-! # Ratio three. Deterministic weighted tests at a terminal price word. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Stat Diffuse Rowan

universe u

variable {n K B L : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z U : Finset (Fin n)} {G F : Draw ι} {e d r M E : ℝ}
    {b h D w : List ι} {ρ ρ' : Fin n → ℝ}

open Chart

variable {p₀ τ c : ℝ} {T : ℕ}

theorem terminal_defect {v : List ι} (hm : ∑ x, ρ x = (A.rank w : ℝ))
    (he : Excess A ρ B 1 p₀ τ) (hv : A.fullImage v ⊆ A.fullImage w) :
    ∑ x ∈ A.fullImage w, |A.pushRow v ρ x - 1| ≤
      2 * (p₀ * (v.length + (B:ℝ)) + τ) := by
  have hs (x : Fin n) : |A.pushRow v ρ x - 1| ≤
      1 - A.pushRow v ρ x + 2 * max (A.pushRow v ρ x - 1) 0 := by
    apply abs_le.mpr
    constructor <;> linarith only [le_max_left (A.pushRow v ρ x - 1) 0,
      le_max_right (A.pushRow v ρ x - 1) 0]
  have ht : ∑ x ∈ A.fullImage w, A.pushRow v ρ x = (A.rank w : ℝ) :=
    (Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx =>
      push_zero A (fun h => hx (hv h)))).trans ((A.pushRow_sum _ _).trans hm)
  apply (Finset.sum_le_sum (fun x _ => hs x)).trans
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, ht, DFA.rank, sub_self, zero_add, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => le_max_right _ _)).trans (he v)

def Reads (A : DFA ι (Fin n)) (w : List ι) (ρ : Fin n → ℝ) (T : ℕ) (E : ℝ) : Prop :=
  ∀ v : List ι, v.length ≤ T →
    ∑ x ∈ A.fullImage w, |A.pushRow (v++w) ρ x - 1| ≤ E

theorem reads (hw : A.PriceMinimizer p₀ w) (hp : 0 ≤ p₀)
    (hY : Y.Nonempty) (hb : 0 < c) (hc : c * (Y.card:ℝ) = A.rank w)
    (hm : Mixer A G.law G.word τ) (hG : ∀ i, (G.word i).length ≤ B)
    (hτ : 0 ≤ τ) (he : 2 * (p₀ * (T + (w.length:ℝ) + B) + n * τ) ≤ E) :
    Reads A w (c • row A Y G) T E := by
  have h := excess_scaled hY (A.fullImage_nonempty w) hm hG hb.le zero_le_one
    (hc.trans (one_mul _).symm) hp hw.loss_image
  rw [one_mul, hc] at h
  have hsum : ∑ x, (c • row A Y G) x = (A.rank w:ℝ) := by
    simp only [Pi.smul_apply,smul_eq_mul, ← Finset.mul_sum, row_mass,hc]
  intro v hv
  apply (terminal_defect hsum h (A.fullImage_append_subset v w)).trans
  have hr := (A.rank_le_card w).trans_eq (Fintype.card_fin n)
  rw [List.length_append,Nat.cast_add]
  apply le_trans _ he
  gcongr

theorem pull (A : DFA ι (Fin n)) {v t : List ι} {x : Fin n}
    (hY : A.act Y v ⊆ Y) (hzero : ∀ y ∉ Y, ρ y = 0) :
    ∑ y ∈ A.hits Y v (cell A Y t x), ρ y = A.pushRow (v ++ t) ρ x := by
  rw [DFA.hits, Finset.sum_filter, DFA.pushRow_apply]
  symm
  apply (Finset.sum_subset (Finset.subset_univ Y) (fun y _ hy => by simp [hzero y hy])).symm.trans
  apply Finset.sum_congr rfl
  intro y hy
  simp only [cell,Finset.mem_filter,DFA.evalFrom_of_append,
    hY (A.mem_act.mpr ⟨y,hy,rfl⟩), true_and]

def triples (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (v : List ι) (Z : Finset (Fin n)) :=
  Z.image (cell A Y v)

theorem distinct {v : List ι} (hs : ∀ z ∈ Z, (cell A Y v z).card = 3) :
    Set.InjOn (cell A Y v) ↑Z := by
  intro x hx y _ he
  obtain ⟨j,hj⟩ := Finset.card_pos.mp ((by decide : 0 < 3).trans_eq (hs x hx).symm)
  have hj' : j ∈ cell A Y v y := he ▸ hj
  exact (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hj').2

theorem Reads.triples_test (h : Reads A w ρ (L+B) E)
    (hzero : ∀ y ∉ Y, ρ y = 0) {u : List ι} (hu : u.length ≤ B)
    (hs : ∀ z ∈ Z, (cell A Y (u++w) z).card = 3) (hZ : Z ⊆ A.fullImage w)
    (v : List ι) (hv : v.length ≤ L) (hY : A.act Y v ⊆ Y) :
    ∑ T ∈ triples A Y (u++w) Z, |(∑ y ∈ A.hits Y v T, ρ y)-1| ≤ E := by
  rw [triples,Finset.sum_image (distinct hs)]
  apply le_trans _ (h (v++u) (by simpa only [List.length_append] using Nat.add_le_add hv hu))
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hZ (fun _ _ _ => abs_nonneg _))
  exact le_of_eq (Finset.sum_congr rfl fun x _ => by rw [pull A hY hzero,List.append_assoc])

end Cerny.Triple

