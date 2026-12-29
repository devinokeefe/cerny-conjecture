module

public import Cerny.RecordsRouteMixer
public import Cerny.CorrectionScaleCommon
public import Cerny.ChartReturn
public import Cerny.PhaseUniform

/-!
# S1. Uniform one-state mixing and the early return loss

The same mixer works on every closed interior subinterval. It is
chosen before the observation exponent. Its error is a bound on
the full ℓ¹ distance of any two output laws.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Scale

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {q : Point ι}
    {Ω : Type} [Fintype Ω] {d : FiniteLaw Ω} {W : Ω → List ι}
    {ε ρ p h : ℝ}

/-- A route mixer through the first chart's cut. -/
structure Access (q : Point ι) (A : DFA ι (Fin n)) (d : FiniteLaw Ω)
    (W : Ω → List ι) : Prop where
  short : ∀ i, (W i).length ≤ q.T
  mix : Mixer A d W ((n : ℝ) ^ (-12 : ℝ))
  duration : ∀ i, (W i ++ q.B).length ≤ 2 * q.T

namespace Access

variable (a : Access q A d W)

include a

theorem loss (i : Ω) :
    A.rank q.B - A.rank (q.B ++ (W i ++ q.B)) ≤ A.activeLoss q.B q.T := by
  simpa only [DFA.rank, DFA.fullImage_append] using A.le_activeLoss (a.duration i)

theorem loss_real (i : Ω) :
    (A.rank q.B : ℝ) - A.rank (q.B ++ (W i ++ q.B)) ≤ A.activeLoss q.B q.T := by
  rw [sub_le_iff_le_add]
  have hi := a.loss i
  exact_mod_cast (by omega : A.rank q.B ≤ A.activeLoss q.B q.T + A.rank (q.B ++ (W i ++ q.B)))

/-- Every input law returns near the uniform law of the chart. -/
theorem near (b : FiniteLaw (Fin n)) :
    (A.wordLaw d (fun i => W i ++ q.B) b).lone
      (FiniteLaw.uniformOn (A.fullImage q.B) (A.fullImage_nonempty q.B)) ≤
      (n : ℝ) ^ (-12 : ℝ) + 2 * A.activeLoss q.B q.T / (A.rank q.B : ℝ) :=
  a.mix.return_near b a.loss_real

theorem near_input (x : Fin n) :
    (outputLaw A d (fun i => W i ++ q.B) x).lone
      (FiniteLaw.uniformOn (A.fullImage q.B) (A.fullImage_nonempty q.B)) ≤
      (n : ℝ) ^ (-12 : ℝ) + 2 * A.activeLoss q.B q.T / (A.rank q.B : ℝ) := by
  have h := a.near (FiniteLaw.point x)
  rw [wordLaw_eq] at h
  have he : (FiniteLaw.point x).mixture (outputLaw A d (fun i => W i ++ q.B)) =
      outputLaw A d (fun i => W i ++ q.B) x := by
    apply FiniteLaw.eq_of_wt_eq
    funext y
    rw [FiniteLaw.wt_mixture, FiniteLaw.mean_point]
  rwa [he] at h

theorem relative (b : q.Band A ρ p ε h) (i : Ω) :
    10 * ((A.rank q.B : ℝ) - A.rank (q.B ++ (W i ++ q.B))) ≤
      (n : ℝ) ^ (2 + ε - h) * A.activeLoss q.B (powerBudget n h) :=
  (mul_le_mul_of_nonneg_left (a.loss_real i) (by norm_num : (0 : ℝ) ≤ 10)).trans b.mixer

end Access

namespace Routed

variable {S : Sequence.{u}} {D : S.ProfileDrop}
    {q : (j : ℕ) → Point (S.Letter j)} (c : Routed D q ρ)

include c

theorem access :
    ∀ᶠ j in atTop,
      ∃ (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (W : Ω → List (S.Letter j)),
        Access (q j) (S.A j) d W := by
  filter_upwards [c.good, c.route, S.grows.eventually (eventually_ge_atTop 2)]
    with j hg hr hn
  obtain ⟨Ω, hΩ, d, W, hw, hm⟩ := route_mixer (D.strict j).1.connected hn
  refine ⟨Ω, hΩ, d, W, fun i => (hw i).trans hr, hm, ?_⟩
  intro i
  rw [List.length_append, two_mul]
  exact Nat.add_le_add ((hw i).trans hr) hg.select.short

theorem access_band (he : 0 < ε) :
    ∀ᶠ j in atTop,
      ∃ (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (W : Ω → List (S.Letter j)),
        Access (q j) (S.A j) d W ∧
        ∀ h : ℝ, 2 + ε ≤ h → h ≤ D.p - ε → (q j).Band (S.A j) ρ D.p ε h := by
  filter_upwards [c.access, c.toCommon.uniform_loss he] with j ha hb
  obtain ⟨Ω, hΩ, d, W, h⟩ := ha
  exact ⟨Ω, hΩ, d, W, h, hb⟩

end Routed

end Cerny.Scale
