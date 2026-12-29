module

public import Cerny.RowanInput

/-!
# Rowan (2)–(6). Finite stopped products

The sample space is a full finite product. The update is kept abstract
here. Later a state is a word, with each fresh draw prepended to it.
Every terminal output includes the number of draws actually used.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

abbrev Path (Ω : Type) (N : ℕ) : Type :=
  Nat.rec (motive := fun _ => Type) Unit (fun _ X => Ω × X) N

variable {Ω : Type} [Fintype Ω] {X : Type*}

@[implicit_reducible] instance pathFinite (N : ℕ) : Fintype (Path Ω N) :=
  Nat.rec (motive := fun k => Fintype (Path Ω k))
    (inferInstanceAs (Fintype Unit))
    (fun k f => by
      letI : Fintype (Path Ω k) := f
      exact inferInstanceAs (Fintype (Ω × Path Ω k))) N

def iid (p : FiniteLaw Ω) : (N : ℕ) → FiniteLaw (Path Ω N)
  | 0 => FiniteLaw.point ()
  | N + 1 => p.prod (iid p N)

theorem iid_succ_mean (p : FiniteLaw Ω) (N : ℕ) (f : Path Ω (N+1) → ℝ) :
    (iid p (N+1)).mean f = p.mean (fun i => (iid p N).mean (fun z => f (i,z))) :=
  p.mean_prod (iid p N) f

variable (p : FiniteLaw Ω) (step : Ω → X → X) (active : X → Prop)

open scoped Classical in
def stop : (N : ℕ) → X → Path Ω N → ℕ × X
  | 0, x, _ => (0,x)
  | N + 1, x, z =>
    if active x then
      let child := stop N (step z.1 x) z.2
      (child.1 + 1, child.2)
    else (0,x)

omit [Fintype Ω] in
theorem stop_on {x : X} (h : active x) {N : ℕ} (z : Path Ω (N+1)) :
    stop step active (N+1) x z =
      ((stop step active N (step z.1 x) z.2).1 + 1, (stop step active N (step z.1 x) z.2).2) := by
  simp only [stop, ite_eq_left h]

omit [Fintype Ω] in
theorem stop_off {x : X} (h : ¬active x) {N : ℕ} (z : Path Ω N) :
    stop step active N x z = (0,x) := by
  cases N <;> simp only [stop, ite_eq_right h]

omit [Fintype Ω] in
theorem stop_spec (N : ℕ) (x : X) (z : Path Ω N) :
    (stop step active N x z).1 ≤ N ∧
    ((stop step active N x z).1 < N → ¬ active (stop step active N x z).2) := by
  induction N generalizing x with
  | zero => simp only [stop, le_refl, lt_self_iff_false, false_implies, and_self]
  | succ N ih =>
    by_cases h : active x
    · rw [stop_on step active h]
      simpa only [Nat.add_le_add_iff_right, Nat.add_lt_add_iff_right] using ih (step z.1 x) z.2
    · rw [stop_off step active h]
      exact ⟨Nat.zero_le _, fun _ => h⟩

open scoped Classical in
def visits (g : X → ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | N+1, x => if active x then g x + p.mean (fun i => visits g N (step i x)) else 0

def duration (N : ℕ) (x : X) :=
  (iid p N).mean fun z => ((stop step active N x z).1 : ℝ)

theorem duration_le (N : ℕ) (x : X) : duration p step active N x ≤ N :=
  (iid p N).mean_le fun z => Nat.cast_le.mpr (stop_spec step active N x z).1

theorem duration_visits (N : ℕ) (x : X) :
    duration p step active N x = visits p step active (fun _ => 1) N x := by
  induction N generalizing x with
  | zero => simp only [duration, stop, Nat.cast_zero, FiniteLaw.mean_const, visits]
  | succ N ih =>
    by_cases h : active x
    · rw [visits, ite_eq_left h]
      simp_rw [← ih]
      unfold duration
      rw [iid_succ_mean]
      simp only [stop_on step active h, Nat.cast_add, Nat.cast_one, FiniteLaw.mean_add,
        FiniteLaw.mean_const]
      rw [add_comm]
    · simp only [duration, visits, ite_eq_right h, stop_off step active h, Nat.cast_zero,
        FiniteLaw.mean_const]

theorem visits_add (f g : X → ℝ) (N : ℕ) (x : X) :
    visits p step active (fun y => f y + g y) N x =
      visits p step active f N x + visits p step active g N x := by
  induction N generalizing x with
  | zero => simp [visits]
  | succ N ih =>
    by_cases h : active x
    · simp only [visits, ite_eq_left h, ih, p.mean_add]
      ring
    · simp [visits, h]

end Cerny.Rowan
