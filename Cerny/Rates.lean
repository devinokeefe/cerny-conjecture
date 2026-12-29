module

public import Cerny.Targets

/-!
# Rates relative to the state count

These are upper bounds on absolute values. Lower bounds such as 1 ≤ P appear
separately. When a relative bound is intended the input function is the ratio.
-/

@[expose] public section

open Filter

namespace Cerny

/-- For each positive exponent its threshold may be different. -/
def Subpower (n : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |f i| ≤ (n i : ℝ) ^ ε

/-- One fixed positive exponent and one eventual threshold. -/
def PowerSmall (n : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, |f i| ≤ (n i : ℝ) ^ (-ε)

variable {n : ℕ → ℕ} {f g : ℕ → ℝ}

theorem Subpower.mono (hf : Subpower n f) (h : ∀ᶠ i in atTop, |g i| ≤ |f i|) :
    Subpower n g := by
  intro ε hε
  filter_upwards [hf ε hε, h] with i hi hgi using hgi.trans hi

theorem PowerSmall.mono (hf : PowerSmall n f) (h : ∀ᶠ i in atTop, |g i| ≤ |f i|) :
    PowerSmall n g := by
  obtain ⟨ε, hε, he⟩ := hf
  refine ⟨ε, hε, ?_⟩
  filter_upwards [he, h] with i hi hgi using hgi.trans hi

theorem Subpower.mul (hf : Subpower n f) (hg : Subpower n g) (hn : Tendsto n atTop atTop) :
    Subpower n (fun i => f i * g i) := by
  intro ε hε
  have h₂ := half_pos hε
  filter_upwards [hf _ h₂, hg _ h₂, hn.eventually (eventually_gt_atTop 0)] with i hfi hgi hi
  have hi' : 0 < (n i : ℝ) := Nat.cast_pos.mpr hi
  rw [abs_mul]
  apply (mul_le_mul hfi hgi (abs_nonneg _) ((abs_nonneg _).trans hfi)).trans
  rw [← Real.rpow_add hi', add_halves]

theorem PowerSmall.mul_subpower (hf : PowerSmall n f) (hg : Subpower n g)
    (hn : Tendsto n atTop atTop) : PowerSmall n (fun i => f i * g i) := by
  obtain ⟨ε, hε, he⟩ := hf
  have h₂ := half_pos hε
  refine ⟨ε / 2, h₂, ?_⟩
  filter_upwards [he, hg _ h₂, hn.eventually (eventually_gt_atTop 0)] with i hfi hgi hi
  have hi' : 0 < (n i : ℝ) := Nat.cast_pos.mpr hi
  rw [abs_mul]
  apply (mul_le_mul hfi hgi (abs_nonneg _) ((abs_nonneg _).trans hfi)).trans
  rw [← Real.rpow_add hi', show -ε + ε / 2 = -(ε / 2) by ring]

end Cerny
