module

public import Cerny.RecordsRouteLaw
public import Cerny.PhaseUniformCost

/-!
# S1 to S2. Inputs to the full physical chart

Here H is the physical horizon and b is the common access budget.
The rank-loss cutoffs are integers. They cover every command in the
window and every realization of the route mixer, respectively.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

universe u

variable {n : ℕ} {ι : Type u} {Ω : Type} [Fintype Ω]

structure FullInput (A : DFA ι (Fin n)) (B : List ι) (H b d d₀ : ℕ)
    (α δ : ℝ) (p : FiniteLaw Ω) (W : Ω → List ι) : Prop where
  dense : α * n ≤ (A.rank B : ℝ)
  base : n ^ 2 ≤ b
  room : b ≤ H
  cost : ∀ i, (W i).length + B.length ≤ b
  mixer : Mixer A p W ((n : ℝ) ^ (-12 : ℝ))
  lower : (n : ℝ) ^ δ ≤ d
  upper : (d : ℝ) ≤ (n : ℝ) ^ (1 - δ)
  relative : 10 * (d₀ : ℝ) ≤ (n : ℝ) ^ (-δ) * d
  loss : ∀ v : List ι, v.length ≤ 2 * H → A.rank B - (A.act (A.fullImage B) v).card ≤ d
  early : ∀ i, A.rank B - A.rank (B ++ (W i ++ B)) ≤ d₀
  returned : ∀ μ : FiniteLaw (Fin n), (A.wordLaw p (fun i => W i ++ B) μ).lone
    (FiniteLaw.uniformOn (A.fullImage B) (A.fullImage_nonempty B)) ≤
      (n : ℝ) ^ (-12 : ℝ) + 2 * d₀ / (A.rank B : ℝ)

variable {A : DFA ι (Fin n)} {q : Point ι} {p : FiniteLaw Ω}
    {W : Ω → List ι} {δ ρ h α r : ℝ}

theorem Access.full_input (a : Access q A p W) (z : q.Charged A ρ r δ h 2)
    (hn : 1 ≤ (n : ℝ)) (hr : 0 < ρ) (hl : 2 + 2 * δ ≤ h) (hu : h + 2 * δ ≤ r)
    (hd : α * n ≤ (A.rank q.B : ℝ)) :
    FullInput A q.B (powerBudget n h) (2 * q.T) (A.activeLoss q.B (2 * powerBudget n h))
      (A.activeLoss q.B q.T) α δ p W := by
  refine ⟨hd, z.toGood.quadratic.trans (by omega), z.room_time, ?_, a.mix, ?_, ?_, ?_,
    fun _ hv => z.test hv, a.loss, a.near⟩
  · intro i
    rw [two_mul]
    exact Nat.add_le_add (a.short i) z.select.short
  · exact (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hl, hr])).trans z.floor_loss
  · exact z.cap.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hu]))
  · exact z.mixer_ratio.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hl])) (Nat.cast_nonneg _))

end Cerny.Scale
