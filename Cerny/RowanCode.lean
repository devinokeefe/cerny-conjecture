module

public import Cerny.RowanInput
public import Mathlib.Data.Fintype.BigOperators

/-!
# Rowan (7). Entropy of a record with an optional second field

Reserve half the probability for the absent field, and split the other
half uniformly over its possible values. The first field uses its actual
marginal. This is an upper bound regardless of dependence between fields.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Finset Real

variable {Ω T Γ : Type*} [Fintype Ω] [Fintype T] [Fintype Γ] [Nonempty Γ]

def extraLaw (Γ : Type*) [Fintype Γ] [Nonempty Γ] : FiniteLaw (Option Γ) where
  wt y := match y with
    | none => 1/2
    | some _ => 1 / (2 * (Fintype.card Γ : ℝ))
  nonneg y := by cases y <;> positivity
  sum_eq_one := by
    have hp : 0 < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [Fintype.sum_option]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring

theorem extraLaw_pos (x : Option Γ) : 0 < (extraLaw Γ).wt x := by
  have hp : 0 < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  cases x <;> simp only [extraLaw] <;> positivity

theorem extraLaw_cost {P : Prop} [Decidable P] (x : Γ) :
    -log ((extraLaw Γ).wt (if P then some x else none)) =
      log 2 + flag P * log (Fintype.card Γ) := by
  have hp : 0 < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h : P
  · simp only [ite_eq_left h, flag_of_true h, one_mul, extraLaw, one_div, log_inv,
      neg_neg, log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne']
  · simp [h, extraLaw, one_div]

omit [Nonempty Γ] in
theorem join_cost (p : FiniteLaw Ω) (A : Ω → T) (Y : Ω → Γ)
    (q : FiniteLaw Γ) (hq : ∀ y, 0 < q.wt y) :
    (p.transport (fun i => (A i, Y i))).entropy ≤
      (p.transport A).entropy + p.mean (fun i => -log (q.wt (Y i))) := by
  let Z := fun i => (A i, Y i)
  let t := p.transport A
  have hs (y : T × Γ) (h : 0 < (p.transport Z).wt y) : 0 < (t.prod q).wt y := by
    have ht : (p.transport Z).wt y ≤ t.wt y.1 :=
      p.mean_mono fun i => flag_mono fun he => congrArg Prod.fst he
    exact mul_pos (h.trans_le ht) (hq _)
  have h := (p.transport Z).entropy_test (t.prod q) hs 0
  simp only [zero_mul, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  apply h.trans_eq
  rw [p.mean_transport]
  have he : (p.transport A).entropy = p.mean (fun i => -log (t.wt (A i))) := by
    rw [← p.mean_transport A (fun y => -log (t.wt y))]
    simp only [t, FiniteLaw.entropy, FiniteLaw.mean, mul_neg, neg_mul]
  rw [he, ← p.mean_add]
  apply sum_congr rfl
  intro i _
  rcases (p.nonneg i).eq_or_lt with hz | hz
  · rw [← hz, zero_mul, zero_mul]
  have ht : 0 < t.wt (A i) := by
    apply lt_of_lt_of_le _ (single_le_sum
      (f := fun k => p.wt k * flag (A k = A i))
      (fun k _ => mul_nonneg (p.nonneg k) (flag_nonneg _)) (mem_univ i))
    simpa using hz
  simp only [FiniteLaw.wt_prod, Z, log_mul ht.ne' (hq _).ne', neg_add]

theorem extra_cost (p : FiniteLaw Ω) (A : Ω → T) (Z : Ω → Γ)
    (Cap : Ω → Prop) [DecidablePred Cap] :
    (p.transport (fun i => (A i, if Cap i then some (Z i) else none))).entropy ≤
      (p.transport A).entropy + (log 2 + p.prob Cap * log (Fintype.card Γ)) := by
  apply (join_cost p A _ (extraLaw Γ) extraLaw_pos).trans_eq
  simp only [extraLaw_cost, p.mean_add, p.mean_const, p.mean_mul, FiniteLaw.prob]

end Cerny.Rowan
