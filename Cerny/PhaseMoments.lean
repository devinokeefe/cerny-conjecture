module

public import Cerny.FiniteLaw
public import Cerny.PhaseTangent

/-!
# B.2. Finite row moments

A row is the list of current positions of the origins R. Different origins
may occupy the same state. All formulas here count them with multiplicity.
In particular the translation and minimax estimates apply before any cutoff.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset

variable {Ω R Q : Type*} [Fintype Ω] [Fintype R]

/-- X ω r gives the current state of origin r. -/
structure Rows (Ω R Q : Type*) [Fintype Ω] where
  law : FiniteLaw Ω
  X : Ω → R → Q

namespace Rows

variable (M : Rows Ω R Q)

def row (a : Q → ℝ) (ω : Ω) : ℝ := ∑ r, a (M.X ω r)

def C (a b : Q → ℝ) : ℝ := M.law.mean fun ω => M.row a ω * M.row b ω

def D (a b : Q → ℝ) : ℝ :=
  M.law.mean fun ω => ∑ r, a (M.X ω r) * b (M.X ω r)

lemma C_self (a : Q → ℝ) : M.C a a = M.law.mean (fun ω => (M.row a ω) ^ 2) := by
  simp [C, sq]

lemma D_self (a : Q → ℝ) : M.D a a = M.law.mean (fun ω => ∑ r, a (M.X ω r) ^ 2) := by
  simp [D, sq]

lemma C_nonneg (a : Q → ℝ) : 0 ≤ M.C a a := by
  rw [C_self]
  exact M.law.mean_nonneg fun _ => sq_nonneg _

lemma D_nonneg (a : Q → ℝ) : 0 ≤ M.D a a := by
  rw [D_self]
  exact M.law.mean_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _

/-- B.2.18. No injectivity assumption on X. -/
theorem C_le_D (a : Q → ℝ) : M.C a a ≤ Fintype.card R * M.D a a := by
  rw [C_self, D_self, ← FiniteLaw.mul_mean]
  apply M.law.mean_mono
  intro ω
  simpa [row] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : R => (1 : ℝ)) (fun r => a (M.X ω r))

lemma D_le_card {b : Q → ℝ} (hb : ∀ q, |b q| ≤ 1) :
    M.D b b ≤ Fintype.card R := by
  rw [D_self]
  apply M.law.mean_le
  intro ω
  calc
    _ ≤ ∑ _ : R, (1 : ℝ) := by
      apply sum_le_sum
      intro r _
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hb _) 2).trans (one_pow _).le
    _ = _ := by simp

lemma C_le_sq_card {b : Q → ℝ} (hb : ∀ q, |b q| ≤ 1) :
    M.C b b ≤ (Fintype.card R : ℝ) ^ 2 := by
  rw [sq]
  exact (M.C_le_D b).trans (mul_le_mul_of_nonneg_left (M.D_le_card hb) (Nat.cast_nonneg _))

@[simp] lemma row_zero (ω : Ω) : M.row 0 ω = 0 := by simp [row]

@[simp] lemma C_zero (a : Q → ℝ) : M.C a 0 = 0 := by simp [C]

@[simp] lemma D_zero (a : Q → ℝ) : M.D a 0 = 0 := by simp [D]

lemma row_add_smul (a b : Q → ℝ) (s : ℝ) (ω : Ω) :
    M.row (a + s • b) ω = M.row a ω + s * M.row b ω := by
  simp [row, sum_add_distrib, mul_sum]

lemma C_sub_self (b a : Q → ℝ) :
    M.C (b - a) (b - a) = M.C b b - 2 * M.C b a + M.C a a := by
  unfold C
  rw [← FiniteLaw.mul_mean, ← FiniteLaw.mean_sub, ← FiniteLaw.mean_add]
  congr 1
  funext ω
  simp [row, sum_sub_distrib]
  ring

lemma C_sub (b a x : Q → ℝ) :
    M.C (b - a) x = M.C b x - M.C a x := by
  unfold C
  rw [← FiniteLaw.mean_sub]
  simp [row, sum_sub_distrib, sub_mul]

lemma C_add_smul (b a x : Q → ℝ) (s : ℝ) :
    M.C b (a + s • x) = M.C b a + s * M.C b x := by
  unfold C
  rw [← FiniteLaw.mul_mean, ← FiniteLaw.mean_add]
  congr 1
  funext ω
  rw [row_add_smul]
  ring

lemma C_self_add_smul (a x : Q → ℝ) (s : ℝ) :
    M.C (a + s • x) (a + s • x) = M.C a a + 2 * s * M.C a x + s ^ 2 * M.C x x := by
  unfold C
  rw [← FiniteLaw.mul_mean, ← FiniteLaw.mul_mean, ← FiniteLaw.mean_add, ← FiniteLaw.mean_add]
  congr 1
  funext ω
  rw [row_add_smul]
  ring

lemma D_self_add_smul (a x : Q → ℝ) (s : ℝ) :
    M.D (a + s • x) (a + s • x) = M.D a a + 2 * s * M.D a x + s ^ 2 * M.D x x := by
  unfold D
  rw [← FiniteLaw.mul_mean, ← FiniteLaw.mul_mean, ← FiniteLaw.mean_add, ← FiniteLaw.mean_add]
  congr 1
  funext ω
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  simp
  ring

variable [Fintype Q]

open scoped Classical in
def coefficient (w : Ω → R → ℝ) (q : Q) : ℝ :=
  M.law.mean fun ω => ∑ r, if M.X ω r = q then w ω r else 0

lemma coefficient_eval (w : Ω → R → ℝ) (a : Q → ℝ) :
    ∑ q, M.coefficient w q * a q =
      M.law.mean (fun ω => ∑ r, w ω r * a (M.X ω r)) := by
  classical
  unfold coefficient
  simp_rw [← FiniteLaw.mean_mul]
  rw [← FiniteLaw.mean_sum]
  congr 1
  funext ω
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp [ite_mul]

lemma C_coefficient (a x : Q → ℝ) :
    ∑ q, M.coefficient (fun ω _ => M.row x ω) q * a q = M.C a x := by
  rw [coefficient_eval, C]
  simp_rw [← mul_sum]
  congr 1
  funext ω
  exact mul_comm _ _

lemma D_coefficient (a x : Q → ℝ) :
    ∑ q, M.coefficient (fun ω r => x (M.X ω r)) q * a q = M.D a x := by
  rw [coefficient_eval, D]
  simp [mul_comm]

end Rows

end Cerny.Phase
