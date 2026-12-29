module

public import Cerny.PhaseOptimum

/-!
# B.2. Pullback accounting for every terminal fibre

All sums run over nonempty fibres of the specified terminal map. A shift
can remove some of these outputs. Each removed output contributes at most
two to the optimized shifted loss.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset

/-- A finite weighted menu of regularization and tangent scales. -/
structure Grid (T : Type*) [Fintype T] where
  law : FiniteLaw T
  t : T → ℝ
  δ : T → ℝ
  t_nonneg : ∀ i, 0 ≤ t i
  δ_pos : ∀ i, 0 < δ i

variable {Ω R Q Q' Y T : Type*} [Fintype Ω] [Fintype R] [Fintype T]

def cell (R : Type*) [Fintype R] (f : Q → Y) (y : Y) (q : Q) : ℝ :=
  flag (f q = y) - 1 / (Fintype.card R : ℝ)

lemma abs_cell [Nonempty R] (f : Q → Y) (y : Y) (q : Q) : |cell R f y q| ≤ 1 := by
  have h : 1 ≤ (Fintype.card R : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card R from Fintype.card_pos)
  have hpos : 0 < (Fintype.card R : ℝ) := by linarith
  have hq : 1 / (Fintype.card R : ℝ) ≤ 1 := by rw [div_le_iff₀ hpos]; linarith
  unfold cell
  rw [abs_le]
  constructor <;> linarith [flag_le_one (f q = y), flag_nonneg (f q = y), div_pos one_pos hpos]

namespace Rows

variable (M : Rows Ω R Q) (D : Grid T)

lemma row_cell [Nonempty R] (f : Q → Y) (y : Y) (ω : Ω) :
    M.row (cell R f y) ω =
      (∑ r, flag (f (M.X ω r) = y)) - 1 := by
  have hp : 0 < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold row cell
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hp.ne']

lemma C_missed [Nonempty R] (f : Q → Y) (y : Y) (hy : ∀ q, f q ≠ y) :
    M.C (cell R f y) (cell R f y) = 1 := by
  rw [C_self]
  simp [row_cell, hy, flag]

def testLoss (b : Q → ℝ) : ℝ :=
  M.C b b + D.law.mean (fun i => M.optimum (D.t i) (D.δ i) b)

lemma testLoss_lower (b : Q → ℝ) : M.C b b ≤ M.testLoss D b :=
  le_add_of_nonneg_right (D.law.mean_nonneg fun i =>
    M.optimum_nonneg (D.t_nonneg i) (D.δ_pos i).le)

lemma testLoss_upper (b : Q → ℝ) : M.testLoss D b ≤ 2 * M.C b b := by
  rw [testLoss, two_mul]
  exact add_le_add le_rfl (D.law.mean_le fun i =>
    M.optimum_le (D.t_nonneg i) (D.δ_pos i).le)

lemma push_testLoss (g : Q → Q') (b : Q' → ℝ) :
    (M.push g).testLoss D b ≤ M.testLoss D (b ∘ g) := by
  rw [testLoss, testLoss, push_C]
  exact add_le_add le_rfl (D.law.mean_mono fun i =>
    M.push_optimum g b (D.t_nonneg i) (D.δ_pos i).le)

variable [Fintype Q] [Fintype Q'] [DecidableEq Y]

def totalLoss (f : Q → Y) : ℝ :=
  ∑ y ∈ univ.image f, M.testLoss D (cell R f y)

/-- B.2.30. Explicit account of the missing fibres in the translation.
No property of g other than its being a map is assumed. -/
theorem push_totalLoss [Nonempty R] (g : Q → Q') (f : Q' → Y) :
    (M.push g).totalLoss D f ≤ M.totalLoss D (f ∘ g) +
      2 * (((univ.image f).card : ℝ) - (univ.image (f ∘ g)).card) := by
  let S := univ.image (f ∘ g)
  let U := univ.image f
  have hsub : S ⊆ U := by
    intro y hy
    obtain ⟨q, _, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨g q, mem_univ _, rfl⟩
  let h (y : Y) := (M.push g).testLoss D (cell R f y)
  have hold : ∑ y ∈ S, h y ≤ M.totalLoss D (f ∘ g) :=
    sum_le_sum fun y _ => M.push_testLoss D g (cell R f y)
  have hmiss : ∑ y ∈ U \ S, h y ≤ 2 * ((U.card : ℝ) - S.card) := by
    calc
      _ ≤ ∑ _ ∈ U \ S, (2 : ℝ) := by
        apply sum_le_sum
        intro y hy
        have hnone : ∀ q, (f ∘ g) q ≠ y := fun q hq =>
          (mem_sdiff.mp hy).2 (mem_image.mpr ⟨q, mem_univ _, hq⟩)
        have hbase : (M.push g).C (cell R f y) (cell R f y) = 1 :=
          M.C_missed (f ∘ g) y hnone
        apply ((M.push g).testLoss_upper D _).trans
        rw [hbase, mul_one]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hsub,
          Nat.cast_sub (card_le_card hsub), mul_comm]
  calc
    _ = (∑ y ∈ U \ S, h y) + ∑ y ∈ S, h y := (sum_sdiff hsub).symm
    _ ≤ _ := by rw [add_comm]; exact add_le_add hold hmiss

end Rows

end Cerny.Phase
