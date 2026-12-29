module

public import Cerny.RowanPath

/-!
# Rowan (4). Removing the oldest draw from a stopped product

The shift appends a fixed draw, while the evolution prepends fresh draws.
Their actions commute. A one-step inequality thus extends by induction
to expected occupation costs, even though the shifted process can stop
earlier. At the initial state this gives a telescoping bound.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

variable {Ω : Type} [Fintype Ω] {X : Type*}
    (p : FiniteLaw Ω) (step : Ω → X → X) (active : X → Prop)
    {g f : X → ℝ}

open scoped Classical in
theorem visits_succ (g : X → ℝ) (N : ℕ) (x : X) :
    visits p step active g (N+1) x =
      if active x then g x + p.mean (fun i => visits p step active g N (step i x)) else 0 := by
  rw [visits]

theorem visits_nonneg (hg : ∀ x, 0 ≤ g x) (N : ℕ) (x : X) :
    0 ≤ visits p step active g N x := by
  induction N generalizing x with
  | zero => simp [visits]
  | succ N ih =>
    rw [visits]
    split
    · exact add_nonneg (hg x) (p.mean_nonneg fun _ => ih _)
    · exact le_rfl

theorem visits_next (hg : ∀ x, 0 ≤ g x) (N : ℕ) (x : X) :
    visits p step active g N x ≤ visits p step active g (N+1) x := by
  induction N generalizing x with
  | zero =>
    rw [visits]
    exact visits_nonneg p step active hg _ _
  | succ N ih =>
    rw [visits_succ p step active g (N+1), visits_succ p step active g N x]
    split
    · exact add_le_add le_rfl (p.mean_mono fun _ => ih _)
    · exact le_rfl

theorem visits_const (a : ℝ) (N : ℕ) (x : X) :
    visits p step active (fun _ => a) N x = a * duration p step active N x := by
  rw [duration_visits]
  induction N generalizing x with
  | zero => simp [visits]
  | succ N ih =>
    by_cases h : active x
    · simp only [visits, ite_eq_left h, ih, p.mul_mean]
      ring
    · simp [visits, h]

theorem visits_upper (hg : ∀ x, 0 ≤ g x) (N : ℕ) (x : X) :
    visits p step active g (N+1) x ≤
      g x + p.mean (fun i => visits p step active g N (step i x)) := by
  rw [visits]
  split
  · exact le_rfl
  · exact add_nonneg (hg x) (p.mean_nonneg fun _ => visits_nonneg p step active hg N _)

variable (shift : Ω → X → X)

/-- A shift can end a run early. Nonnegativity of the shifted cost lets
us bound every surviving tail without conditioning on its survival. -/
theorem visits_shift (hstep : ∀ i k x, step k (shift i x) = shift i (step k x))
    (ha : ∀ i x, active (shift i x) → active x)
    (hg : ∀ x, 0 ≤ g x) (h : ∀ x, active x → p.mean (fun i => g (shift i x)) ≤ f x)
    (N : ℕ) (x : X) :
    p.mean (fun i => visits p step active g N (shift i x)) ≤ visits p step active f N x := by
  induction N generalizing x with
  | zero => simp [visits]
  | succ N ih =>
    by_cases hx : active x
    · apply (p.mean_mono fun i => visits_upper p step active hg N (shift i x)).trans
      rw [p.mean_add, visits_succ p step active f N x, ite_eq_left hx]
      apply add_le_add (h x hx)
      simp only [hstep]
      rw [p.mean_comm p (fun i k => visits p step active g N (shift i (step k x)))]
      exact p.mean_mono fun k => ih (step k x)
    · rw [visits_succ p step active f N x, ite_eq_right hx]
      apply p.mean_le
      intro i
      rw [visits, ite_eq_right (mt (ha _ _) hx)]

/-- For two commuting evolutions agreeing at the initial state, the
initial potential is the only boundary term. -/
theorem visits_telescope (hstep : ∀ i k x, step k (shift i x) = shift i (step k x))
    (ha : ∀ i x, active (shift i x) → active x)
    (hg : ∀ x, 0 ≤ g x) (hf : ∀ x, 0 ≤ f x) {a : ℝ}
    (h : ∀ x, active x → p.mean (fun i => g (shift i x) + f (shift i x)) ≤ f x + a)
    (N : ℕ) (x : X) (hstart : ∀ i, step i x = shift i x) :
    visits p step active g N x ≤ g x + f x + a * duration p step active N x := by
  let w := fun y => g y + f y
  have hw (y : X) : 0 ≤ w y := add_nonneg (hg y) (hf y)
  have h₀ := visits_upper p step active hw N x
  simp only [hstart] at h₀
  have h₁ := h₀.trans (add_le_add le_rfl
    (visits_shift p step active shift hstep ha hw (f := fun y => f y + a) h N x))
  unfold w at h₁
  rw [visits_add p step active g f, visits_add p step active f (fun _ => a), visits_const] at h₁
  linarith only [h₁, visits_next p step active hg N x, visits_next p step active hf N x]

end Cerny.Rowan
