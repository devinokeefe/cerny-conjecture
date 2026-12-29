module

public import Cerny.RowanCode
public import Cerny.PhaseRowanEntropy

/-!
# Ordered return counts. Decoding a compressed array

A code plus its sparse discrepancy from the true map determines every
output. Dependence between the two fields is unrestricted.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Finset Real

variable {Ω κ σ γ : Type*} [Fintype Ω] [Fintype κ] [Fintype σ] [Fintype γ]

theorem entropy_formula (d : FiniteLaw Ω) {T : Type*} [Fintype T] (g : Ω → T) :
      (d.transport g).entropy = d.mean (fun i => -log ((d.transport g).wt (g i))) := by
    rw [← d.mean_transport g (fun y => -log ((d.transport g).wt y))]
    simp only [FiniteLaw.entropy, FiniteLaw.mean, mul_neg, neg_mul]

theorem entropy_refine (d : FiniteLaw Ω) (a : Ω → κ) (f : Ω → σ)
    (hf : ∀ i j, a i = a j → f i = f j) :
    (d.transport f).entropy ≤ (d.transport a).entropy := by
  rw [entropy_formula, entropy_formula]
  apply sum_le_sum
  intro i _
  rcases (d.nonneg i).eq_or_lt with hz | hz
  · rw [← hz, zero_mul, zero_mul]
  have hp : 0 < (d.transport a).wt (a i) := by
    apply lt_of_lt_of_le _ (single_le_sum
      (f := fun j => d.wt j * flag (a j = a i))
      (fun j _ => mul_nonneg (d.nonneg j) (flag_nonneg _)) (mem_univ i))
    simpa using hz
  have hl : (d.transport a).wt (a i) ≤ (d.transport f).wt (f i) :=
    d.mean_mono (fun j => flag_mono (hf j i))
  exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hp hl)) hz.le

theorem decode_entropy [Nonempty κ] (d : FiniteLaw Ω) (a : Ω → κ) (g : Ω → γ)
    (f : Ω → σ) (hf : ∀ i j, a i = a j → g i = g j → f i = f j) :
    (d.transport f).entropy ≤ (d.transport g).entropy + log (Fintype.card κ) := by
  classical
  have hc : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let q : FiniteLaw κ := FiniteLaw.uniformOn univ univ_nonempty
  have hq (x : κ) : q.wt x = (Fintype.card κ : ℝ)⁻¹ := by
    simp [q, FiniteLaw.uniformOn]
  apply (entropy_refine d (fun i => (g i, a i)) f
    (fun i j h => hf i j (congrArg Prod.snd h) (congrArg Prod.fst h))).trans
  apply (Rowan.join_cost d g a q fun x => by rw [hq]; positivity).trans_eq
  simp only [hq, log_inv, neg_neg, d.mean_const]

end Cerny.Pulse
