module

public import Cerny.PhaseAuxiliary

/-!
# B.2. Affine dependence on the history law

The prior on the origins is independent of the history. All formulas for
a fixed trial action are averaged before optimizing. No interchange of
an expectation and a supremum is used.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Rows

variable {Ω Z R Q Y T : Type*} [Fintype Ω] [Fintype Z] [Fintype R] [Fintype T]
    (σ : FiniteLaw Z) (μ : FiniteLaw Ω) (X : Z → Ω → R → Q)

def joint : Rows (Z × Ω) R Q := ⟨σ.prod μ, fun z => X z.1 z.2⟩

def slice (z : Z) : Rows Ω R Q := ⟨μ, X z⟩

lemma joint_C (b a : Q → ℝ) :
    (joint σ μ X).C b a = σ.mean fun z => (slice μ X z).C b a := by
  unfold C joint slice
  exact σ.mean_prod μ _

lemma joint_D (b a : Q → ℝ) :
    (joint σ μ X).D b a = σ.mean fun z => (slice μ X z).D b a := by
  unfold D joint slice
  exact σ.mean_prod μ _

lemma joint_extra (t δ : ℝ) (b a : Q → ℝ) (u : ℝ) :
    (joint σ μ X).extra t δ b a u = σ.mean fun z => (slice μ X z).extra t δ b a u := by
  simp only [extra, tangent, FiniteLaw.mean_add, FiniteLaw.mean_sub, FiniteLaw.mul_mean, FiniteLaw.mean_const,
    joint_C, joint_D]

variable (D : Grid T) (f : Q → Y) (d : Auxiliary Q Y T)

lemma joint_trialCell (y : Y) :
    (joint σ μ X).trialCell D f d y =
      σ.mean fun z => (slice μ X z).trialCell D f d y := by
  unfold trialCell
  rw [joint_C, FiniteLaw.mean_add]
  simp_rw [joint_extra]
  exact congrArg (fun t : ℝ => σ.mean (fun z => (slice μ X z).C (cell R f y) (cell R f y)) + t)
    (D.law.mean_comm σ (fun i z => (slice μ X z).extra (D.t i) (D.δ i) (cell R f y)
      (d.a y i) (d.u y i)))

/-- B.2.34. Fixed pure minimizing action against a mixed history. -/
theorem joint_trialLoss [Fintype Q] [DecidableEq Y] :
    (joint σ μ X).trialLoss D f d =
      σ.mean fun z => (slice μ X z).trialLoss D f d := by
  unfold trialLoss
  simp_rw [joint_trialCell]
  exact (σ.mean_sum _ (fun y z => (slice μ X z).trialCell D f d y)).symm

end Cerny.Phase.Rows
