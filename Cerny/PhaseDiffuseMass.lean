module

public import Cerny.PhaseDiffuseTrim
public import Cerny.CorrectionMask

/-!
# G3. Row sums and mass of the retained relations
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset Stat

variable {n k : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y Z : Finset (Fin n)} {w : List ι}

def mass (M : Fin n → Fin n → ℝ) := ∑ x, ∑ y, M x y

theorem row_sum (hc : ∀ z ∈ Z, (cell A Y w z).card = k) (x : Fin n) :
    ∑ y, flag (adjacent A Y w Z x y) = flag (x ∈ A.hits Y w Z) * (↑(k-1) : ℝ) := by
  classical
  rw [Sparse.flag_sum]
  by_cases hx : x ∈ A.hits Y w Z
  · rw [flag_of_true hx, one_mul]
    obtain ⟨hx, hz⟩ := A.mem_hits.mp hx
    have he : univ.filter (adjacent A Y w Z x) = (cell A Y w (A.evalFrom x w)).erase x := by
      ext y
      simp only [mem_filter, mem_univ, true_and, adjacent, cell, mem_erase, hx, hz, and_true]
      rw [show x ≠ y ↔ y ≠ x from ne_comm,
        show A.evalFrom x w = A.evalFrom y w ↔ A.evalFrom y w = A.evalFrom x w from eq_comm]
      tauto
    rw [he, card_erase_of_mem (show x ∈ cell A Y w (A.evalFrom x w) from mem_filter.mpr ⟨hx, rfl⟩), hc _ hz]
  rw [flag_of_false hx, zero_mul]
  have he : univ.filter (adjacent A Y w Z x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨_, hx', _, _, _, hz⟩ := mem_filter.mp hy
    exact hx (A.mem_hits.mpr ⟨hx', hz⟩)
  simp [he]

theorem count_cells (hc : ∀ z ∈ Z, (cell A Y w z).card = k) :
    (A.hits Y w Z).card = k * Z.card := by
  rw [DFA.hits, ← sum_card_fiberwise_eq_card_filter Y Z (fun x => A.evalFrom x w)]
  unfold cell at hc
  rw [sum_congr rfl hc, sum_const, smul_eq_mul, Nat.mul_comm]

theorem total (hc : ∀ z ∈ Z, (cell A Y w z).card = k) :
    (∑ x, ∑ y, flag (adjacent A Y w Z x y)) = (↑(k * (k-1) : ℕ) : ℝ) * Z.card := by
  simp_rw [row_sum hc]
  rw [← sum_mul, Sparse.flag_sum, filter_mem_eq_inter, univ_inter, count_cells hc,
    Nat.cast_mul, Nat.cast_mul]
  ring

variable {F G : Draw ι} {u : List ι} {C : F.Ω × G.Ω → Finset (Fin n)} {Q : ℕ}

/-- The integer Q counts discarded output labels. -/
structure Frame (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (u : List ι) (Z : Finset (Fin n))
    (k : ℕ) (F G : Draw ι) (C : F.Ω × G.Ω → Finset (Fin n)) (Q : ℕ) : Prop where
  sub : ∀ i, C i ⊆ Z
  size : ∀ i, ∀ z ∈ C i, (cell A Y (word F G u i) z).card = k
  lost : ∀ i, Z.card - (C i).card ≤ Q

namespace Frame

variable (h : Frame A Y u Z k F G C Q)
include h

theorem matrix_mass : mass (matrix A Y u F G C) =
    (↑(k * (k-1) : ℕ) : ℝ) * (F.law.prod G.law).mean (fun i => ↑(C i).card) := by
  let p := F.law.prod G.law
  let g := fun x y i => flag (adjacent A Y (word F G u i) (C i) x y)
  change (∑ x, ∑ y, p.mean (g x y)) = _
  simp_rw [← p.mean_sum univ (g _)]
  rw [← p.mean_sum univ (fun x i => ∑ y, g x y i)]
  unfold g
  simp_rw [fun i => total (h.size i)]
  exact p.mul_mean _ _

theorem upper : mass (matrix A Y u F G C) ≤ (↑(k * (k-1) : ℕ) : ℝ) * Z.card := by
  rw [h.matrix_mass]
  exact mul_le_mul_of_nonneg_left ((F.law.prod G.law).mean_le fun i =>
    Nat.cast_le.mpr (card_le_card (h.sub i))) (Nat.cast_nonneg _)

theorem gap {M : Fin n → Fin n → ℝ}
    (hm : mass M ≤ (↑(k * (k-1) : ℕ) : ℝ) * Z.card) :
    mass M - mass (matrix A Y u F G C) ≤ (k : ℝ)^2 * Q := by
  rw [h.matrix_mass]
  apply (sub_le_sub_right hm _).trans
  rw [← mul_sub, ← (F.law.prod G.law).mean_const (Z.card : ℝ), ← FiniteLaw.mean_sub]
  have he (i : F.Ω × G.Ω) : (Z.card : ℝ) - (C i).card ≤ Q := by
    rw [← Nat.cast_sub (card_le_card (h.sub i))]
    exact Nat.cast_le.mpr (h.lost i)
  refine (mul_le_mul_of_nonneg_left ((F.law.prod G.law).mean_le he) (Nat.cast_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sq, Nat.cast_mul]
  gcongr
  exact Nat.sub_le _ _

end Frame

end Cerny.Diffuse
