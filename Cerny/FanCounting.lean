module

public import Cerny.FiniteLaw
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.BigOperators

/-!
# Case B, §6.2. Weighted reverse counting

Count all histories with weight equal to the product of the sampled test
weights. Only failing tests have outgoing branches. Forward mass increases
by at least s times the bad mass. Reverse mass at any terminal map increases
by at most the number of compatible commands at one step.
-/

@[expose] public section
noncomputable section

namespace Cerny

/-- A command depends on the current history, a test and the branch index. -/
structure BranchRule (α T : Type*) (s L : ℕ) where
  bad : T → List α → Prop
  step : T → List α → Fin s → List α
  length : ∀ t w j, (step t w j).length ≤ L

namespace BranchRule

variable {α T G : Type*} {s L : ℕ} (B : BranchRule α T s L)
    [Fintype T] (p : FiniteLaw T)

/-- Add one round to a weighted sum over histories. -/
def advance : (List α → ℝ) →ₗ[ℝ] (List α → ℝ) where
  toFun f w := p.mean fun t => flag (B.bad t w) * ∑ j, f (w ++ B.step t w j)
  map_add' f g := by
    funext w
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add, p.mean_add]
  map_smul' c f := by
    funext w
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [← p.mul_mean]
    exact congrArg p.mean (funext fun t => by ring)

/-- Evaluation of the unnormalized measure after j rounds. -/
def weight : ℕ → ((List α → ℝ) →ₗ[ℝ] ℝ)
  | 0 => { toFun := fun f => f [], map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  | j + 1 => (weight j).comp (B.advance p)

theorem weight_zero (f : List α → ℝ) : B.weight p 0 f = f [] := rfl

theorem weight_succ (j : ℕ) (f : List α → ℝ) :
    B.weight p (j + 1) f =
      B.weight p j (fun w => p.mean fun t =>
        flag (B.bad t w) * ∑ r, f (w ++ B.step t w r)) := rfl

/-- B6.2.1. Monotonicity requires a comparison only within the elapsed
cost bound. -/
theorem weight_mono (j : ℕ) {f g : List α → ℝ}
    (h : ∀ w : List α, w.length ≤ j * L → f w ≤ g w) :
    B.weight p j f ≤ B.weight p j g := by
  induction j generalizing f g with
  | zero => exact h [] (Nat.zero_le _)
  | succ j ih =>
    rw [weight_succ, weight_succ]
    apply ih
    intro w hw
    apply p.mean_mono
    intro t
    apply mul_le_mul_of_nonneg_left _ (flag_nonneg _)
    apply Finset.sum_le_sum
    intro r _
    apply h
    rw [List.length_append, Nat.succ_mul]
    exact Nat.add_le_add hw (B.length t w r)

theorem weight_const (j : ℕ) (c : ℝ) :
    B.weight p j (fun _ => c) = c * B.weight p j (fun _ => 1) := by
  have h := map_smul (B.weight p j) c (fun _ => (1 : ℝ))
  simpa only [show c • (fun _ : List α => (1 : ℝ)) = (fun _ => c) by
    funext; simp, smul_eq_mul] using h

theorem weight_sum {ι : Type*} (j : ℕ) (I : Finset ι) (f : ι → List α → ℝ) :
    B.weight p j (fun w => ∑ i ∈ I, f i w) = ∑ i ∈ I, B.weight p j (f i) := by
  rw [← map_sum]
  exact congrArg (B.weight p j) (funext fun _ => (Finset.sum_apply ..).symm)

theorem weight_mean (j : ℕ) (f : T → List α → ℝ) :
    B.weight p j (fun w => p.mean fun t => f t w) =
      p.mean fun t => B.weight p j (f t) := by
  unfold FiniteLaw.mean
  rw [weight_sum B p j Finset.univ (fun t w => p.wt t * f t w)]
  exact Finset.sum_congr rfl fun t _ => map_smul (B.weight p j) (p.wt t) (f t)

/-- B6.2.2. Bad weight at every short history would create many weighted
branches in the forward direction. -/
theorem forward_lower {J : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ w : List α, w.length ≤ J * L → ε ≤ p.prob (fun t => B.bad t w)) :
    (ε * s)^J ≤ B.weight p J (fun _ => 1) := by
  induction J with
  | zero => rw [weight_zero, pow_zero]
  | succ j ih =>
    have hsmall (w : List α) (hw : w.length ≤ j * L) :=
      hbad w (hw.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    rw [pow_succ', weight_succ]
    refine le_trans (mul_le_mul_of_nonneg_left (ih hsmall) (mul_nonneg hε (Nat.cast_nonneg _))) ?_
    rw [← weight_const]
    apply B.weight_mono
    intro w hw
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, p.mean_mul]
    exact mul_le_mul_of_nonneg_right (hsmall w hw) (Nat.cast_nonneg _)

/-- At a fixed terminal observation and any remaining suffix there are
at most K possible current commands. A fixed history contributes at most
one branch of that test. -/
def ReverseBound (read : List α → G) (J K : ℕ) : Prop :=
  ∀ t z (v : List α), v.length ≤ J * L →
    ∃ U : Finset (List α), U.card ≤ K ∧ (∀ u ∈ U, u.length ≤ L) ∧
      ∀ w, flag (B.bad t w) * (∑ i, flag (read (w ++ B.step t w i ++ v) = z)) ≤
        ∑ u ∈ U, flag (read (w ++ u ++ v) = z)

/-- B6.2.3. The same count holds with arbitrary, later fixed commands.
In the induction step only the current test and suffix are exposed. -/
theorem reverse_upper {J K : ℕ} {read : List α → G}
    (hr : B.ReverseBound read J K) (j : ℕ) (z : G) (v : List α)
    (hv : v.length + j * L ≤ J * L) :
    B.weight p j (fun w => flag (read (w ++ v) = z)) ≤ (K : ℝ)^j := by
  induction j generalizing v with
  | zero => rw [weight_zero, pow_zero]; exact flag_le_one _
  | succ j ih =>
    rw [weight_succ, weight_mean]
    apply p.mean_le
    intro t
    obtain ⟨U, hu, hlen, hdom⟩ := hr t z v (by omega)
    refine (B.weight_mono p j (fun w _ => hdom w)).trans ?_
    rw [B.weight_sum]
    have hu' (u : List α) (h : u ∈ U) :
        B.weight p j (fun w => flag (read (w ++ u ++ v) = z)) ≤ (K : ℝ)^j := by
      simp only [List.append_assoc]
      apply ih
      rw [List.length_append]
      rw [Nat.succ_mul] at hv
      have := hlen _ h
      omega
    refine (Finset.sum_le_sum hu').trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (pow_nonneg (Nat.cast_nonneg _) _)

/-- B6.2.4. A response to every prior on tests. -/
theorem response {J K : ℕ} {read : List α → G} {ε : ℝ} {Z : Finset G}
    (hr : B.ReverseBound read J K)
    (hread : ∀ w : List α, w.length ≤ J * L → read w ∈ Z)
    (hε : 0 ≤ ε) (hgap : Z.card * (K : ℝ)^J < (ε * s)^J) :
    ∃ w : List α, w.length ≤ J * L ∧ p.prob (fun t => B.bad t w) < ε := by
  by_contra hn
  have hl := B.forward_lower p (J := J) hε
    (fun w hw => le_of_not_gt (fun h => hn ⟨w, hw, h⟩))
  apply (not_lt_of_ge (hl.trans ?_)) hgap
  have hcover (w : List α) (hw : w.length ≤ J * L) :
      (1 : ℝ) ≤ ∑ z ∈ Z, flag (read w = z) := by
    have he := Finset.single_le_sum (f := fun z => flag (read w = z))
      (fun _ _ => flag_nonneg _) (hread w hw)
    rwa [flag_of_true rfl] at he
  refine (B.weight_mono p J hcover).trans ?_
  rw [weight_sum]
  have hupper (z : G) :
      B.weight p J (fun w => flag (read w = z)) ≤ (K : ℝ)^J := by
    simpa using B.reverse_upper p hr J z [] (by simp)
  exact (Finset.sum_le_sum (s := Z) fun z _ => hupper z).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])

end BranchRule

end Cerny
