module

public import Cerny.ChartAverage

/-!
# Case B, Part 6.3. Simultaneous control of the input trajectories

Each round fixes a common next draw by a weighted mean. A visit to a
bad state multiplies that trajectory's weight by C. The total weight
at most doubles at each round, even though the trajectories can
coalesce and all see the same draw.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {σ Ω : Type*} [Fintype σ] [Fintype Ω] (d : FiniteLaw Ω)
  (f : Ω → σ → σ) (B : σ → Prop) [DecidablePred B]

def badCount (x : σ) : List Ω → ℕ
  | [] => 0
  | i :: is => (if B (f i x) then 1 else 0) + badCount (f i x) is

theorem trajectory_weights {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x, C * d.prob (fun i => B (f i x)) ≤ 1) (ℓ : ℕ) (g : σ → σ)
    (a : σ → ℝ) (ha : ∀ x, 0 ≤ a x) :
    ∃ is : List Ω, is.length = ℓ ∧
      ∑ x, a x * C ^ badCount f B (g x) is ≤ (2 : ℝ) ^ ℓ * ∑ x, a x := by
  induction ℓ generalizing g a with
  | zero => exact ⟨[], rfl, by simp [badCount]⟩
  | succ ℓ ih =>
    let b (i : Ω) (x : σ) := a x * C ^ (if B (f i (g x)) then 1 else 0 : ℕ)
    have hmean (x : σ) : d.mean (fun i => b i x) ≤ 2 * a x := by
      have hn (i : Ω) : b i x ≤ a x * (1 + C * flag (B (f i (g x)))) := by
        apply mul_le_mul_of_nonneg_left _ (ha x)
        by_cases h : B (f i (g x)) <;> simp [h]
      refine (d.mean_mono hn).trans ?_
      rw [FiniteLaw.mul_mean, FiniteLaw.mean_add, FiniteLaw.mean_const,
        FiniteLaw.mul_mean, mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (ha x)
      exact (add_le_add le_rfl (hb (g x))).trans (by norm_num)
    obtain ⟨i, hi⟩ := d.exists_le_mean fun i => ∑ x, b i x
    have hsum : ∑ x, b i x ≤ 2 * ∑ x, a x := by
      refine hi.trans ?_
      rw [d.mean_sum Finset.univ (fun x i => b i x), Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => hmean x
    obtain ⟨is, hl, h⟩ := ih (fun x => f i (g x)) (b i)
      (fun x => mul_nonneg (ha x) (pow_nonneg hc _))
    refine ⟨i :: is, by simp [hl], ?_⟩
    simp only [badCount, pow_add, ← mul_assoc]
    refine h.trans ?_
    rw [pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)

theorem trajectory_choice {K ℓ : ℕ}
    (hb : ∀ x, (2 : ℝ) ^ K * d.prob (fun i => B (f i x)) ≤ 1)
    (hn : Fintype.card σ ≤ 2 ^ ℓ) :
    ∃ is : List Ω, is.length = ℓ ∧ ∀ x, K * badCount f B x is ≤ 2 * ℓ := by
  obtain ⟨is, hl, h⟩ := trajectory_weights d f B (by positivity) hb ℓ id
    (fun _ => 1) (fun _ => by norm_num)
  simp only [id_eq, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  refine ⟨is, hl, ?_⟩
  intro x
  have hs := Finset.single_le_sum (f := fun y => ((2 : ℝ) ^ K) ^ badCount f B y is)
    (fun _ _ => by positivity) (Finset.mem_univ x)
  apply (pow_le_pow_iff_right₀ (show 1 < (2 : ℝ) by norm_num)).mp
  rw [pow_mul, two_mul, pow_add]
  exact (hs.trans h).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity))

end Cerny.Chart
