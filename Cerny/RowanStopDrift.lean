module

public import Cerny.RowanPath

/-!
# Rowan (2). Stopping a nearly stationary coordinate

All estimates hold from each current state, with an arbitrary stopping
criterion decided at that state. A bounded error in estimating the clipped
terminal value is paid once.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

variable {Ω : Type} [Fintype Ω] {X : Type*} {δ B u : ℝ}
    (p : FiniteLaw Ω) (step : Ω → X → X) (active : X → Prop)
    (f : X → ℝ)

theorem stop_drift (hδ : 0 ≤ δ) (hf : ∀ x, |p.mean (fun i => f (step i x)) - f x| ≤ δ)
    (N : ℕ) (x : X) :
    |(iid p N).mean (fun z => f (stop step active N x z).2) - f x| ≤ N * δ := by
  induction N generalizing x with
  | zero => simp [stop]
  | succ N ih =>
    by_cases h : active x
    · rw [iid_succ_mean]
      simp only [stop_on step active h]
      apply (abs_sub_le _ (p.mean (fun i => f (step i x))) _).trans
      rw [← p.mean_sub, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ((p.abs_mean_le _).trans (p.mean_le fun i => ih (step i x))) (hf x)
    · simp only [stop_off step active h, FiniteLaw.mean_const, sub_self, abs_zero]
      positivity

def over (B x : ℝ) := max (x - B) 0

theorem over_nonneg (B x : ℝ) : 0 ≤ over B x := le_max_right _ _

theorem over_le {x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) : over B x ≤ x :=
  max_le (sub_le_self _ hB) hx

theorem over_clip (B x : ℝ) : min x B + over B x = x := by
  rcases le_total x B with h | h
  · rw [min_eq_left h, over, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, over, max_eq_left (sub_nonneg.mpr h)]
    ring

theorem stop_estimate (hδ : 0 ≤ δ)
    (hf : ∀ x, |p.mean (fun i => f (step i x)) - f x| ≤ δ)
    {N : ℕ} {x : X} {a : Path Ω N → ℝ}
    (ha : ∀ z, |a z - min (f (stop step active N x z).2) B| ≤ B * u) :
    |(iid p N).mean a + (iid p N).mean (fun z => over B (f (stop step active N x z).2)) - f x| ≤
      B * u + N * δ := by
  apply (abs_sub_le _ ((iid p N).mean (fun z => f (stop step active N x z).2)) _).trans
  apply add_le_add _ (stop_drift p step active f hδ hf N x)
  rw [← FiniteLaw.mean_add, ← FiniteLaw.mean_sub]
  apply (FiniteLaw.abs_mean_le _ _).trans
  apply FiniteLaw.mean_le
  intro z
  have he (x y : ℝ) : y + over B x - x = y - min x B := by
    linarith only [over_clip B x]
  rw [he]
  exact ha z

end Cerny.Rowan
