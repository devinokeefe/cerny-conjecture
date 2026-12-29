module

public import Cerny.PhaseMoments
public import Cerny.PhaseResidual

/-!
# B.2. Tangent-corrected row energy

The direction and its quadratic cost are computed for an arbitrary
perturbation. The reference quadratic form is independent of u.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Rows

variable {Ω R Q : Type*} [Fintype Ω] [Fintype R] (M : Rows Ω R Q)

def energy (t : ℝ) (b a : Q → ℝ) (u : ℝ) : ℝ :=
  M.C (b - a) (b - a) + slope u * t * M.D a a

def extra (t δ : ℝ) (b a : Q → ℝ) (u : ℝ) : ℝ :=
  2 * M.C b a - M.C a a + tangent δ u (t * M.D a a)

def Gap (t δ : ℝ) (b a : Q → ℝ) (u Δ : ℝ) : Prop :=
  ∀ (a' : Q → ℝ) (u' : ℝ), 0 ≤ u' → u' ≤ 1 →
    M.extra t δ b a' u' - M.extra t δ b a u ≤ Δ

def direction (t : ℝ) (b a : Q → ℝ) (u : ℝ) (x : Q → ℝ) : ℝ :=
  M.C (b - a) x - slope u * t * M.D a x

def quadratic (t u : ℝ) (x : Q → ℝ) : ℝ :=
  M.C x x + slope u * t * M.D x x

def reference (t : ℝ) (x : Q → ℝ) : ℝ := M.C x x + t * M.D x x

variable {t δ u u' Δ : ℝ} {b a : Q → ℝ}

lemma extra_identity :
    M.extra t δ b a u = M.C b b - M.energy t b a u - δ * u ^ 2 / 4 := by
  unfold extra energy tangent
  rw [C_sub_self]
  ring

lemma energy_nonneg (ht : 0 ≤ t) : 0 ≤ M.energy t b a u :=
  add_nonneg (M.C_nonneg _) (mul_nonneg
    (mul_nonneg (by linarith [slope_ge u] : 0 ≤ slope u) ht) (M.D_nonneg _))

lemma extra_zero : M.extra t δ b 0 0 = 0 := by simp [extra, tangent]

lemma extra_le (ht : 0 ≤ t) (hδ : 0 ≤ δ) : M.extra t δ b a u ≤ M.C b b := by
  rw [extra_identity]
  linarith [M.energy_nonneg (b := b) (a := a) (u := u) ht, mul_nonneg hδ (sq_nonneg u)]

lemma quadratic_nonneg (ht : 0 ≤ t) (x : Q → ℝ) : 0 ≤ M.quadratic t u x :=
  add_nonneg (M.C_nonneg _) (mul_nonneg
    (mul_nonneg (by linarith [slope_ge u] : 0 ≤ slope u) ht) (M.D_nonneg _))

lemma quadratic_le (ht : 0 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 1) (x : Q → ℝ) :
    M.quadratic t u x ≤ M.reference t x := by
  unfold quadratic reference
  linarith [mul_le_mul_of_nonneg_right (slope_le hu hu') (mul_nonneg ht (M.D_nonneg x))]

lemma reference_le (ht : 0 ≤ t) (x : Q → ℝ) :
    M.reference t x ≤ 2 * M.quadratic t u x := by
  unfold quadratic reference
  have h := mul_nonneg ht (M.D_nonneg x)
  linarith [mul_le_mul_of_nonneg_right (slope_ge u) h, M.C_nonneg x]

/-- B.2.19. Exact variation along every auxiliary direction. -/
theorem extra_perturb {x : Q → ℝ} {s : ℝ} :
    M.extra t δ b (a + s • x) u - M.extra t δ b a u =
      2 * s * M.direction t b a u x - s ^ 2 * M.quadratic t u x := by
  unfold extra tangent direction quadratic
  rw [C_add_smul, C_self_add_smul, D_self_add_smul, C_sub]
  ring

lemma direction_energy {a' : Q → ℝ} :
    M.energy t b a u - M.energy t b a' u =
      2 * M.direction t b a u (a' - a) - M.quadratic t u (a' - a) := by
  have h := M.extra_perturb (t := t) (δ := 0) (b := b) (a := a) (u := u)
    (x := a' - a) (s := 1)
  rw [one_smul, add_comm a _, sub_add_cancel, extra_identity, extra_identity] at h
  linarith

lemma energy_init (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) :
    M.energy t b b u ≤ t * M.D b b := by
  rw [energy, sub_self, C_zero, zero_add]
  linarith [mul_le_mul_of_nonneg_right (slope_le hu hu') (mul_nonneg ht (M.D_nonneg b))]

lemma energy_step (hu : 0 ≤ u') (hu' : u' ≤ 1) (ht : 0 ≤ t) :
    M.energy (2 * t) b a u' ≤ M.energy t b a u + 2 * (t * M.D a a) := by
  unfold energy
  have h := mul_nonneg ht (M.D_nonneg a)
  linarith [mul_le_mul_of_nonneg_right (slope_le hu hu') h,
    mul_le_mul_of_nonneg_right (slope_ge u) h]

/-- B.2.20. At the last scale the full translated square is recovered. -/
theorem energy_last (ht : 2 * (Fintype.card R : ℝ) ≤ t) :
    M.C b b ≤ 2 * M.energy t b a u := by
  have ht₀ : 0 ≤ t := le_trans (by positivity) ht
  have h : (Fintype.card R : ℝ) ≤ slope u * t := by
    linarith [mul_le_mul_of_nonneg_right (slope_ge u) ht₀]
  have h₁ := M.C_nonneg (b + (-2 : ℝ) • a)
  rw [C_self_add_smul] at h₁
  have h₂ := (M.C_le_D a).trans (mul_le_mul_of_nonneg_right h (M.D_nonneg a))
  unfold energy
  rw [C_sub_self]
  linarith

namespace Gap

variable {M}

lemma nonneg (h : M.Gap t δ b a u Δ) (hu : 0 ≤ u) (hu' : u ≤ 1) : 0 ≤ Δ := by
  simpa using h a u hu hu'

lemma near_zero (h : M.Gap t δ b a u Δ) : -Δ ≤ M.extra t δ b a u := by
  have h' := h 0 0 le_rfl zero_le_one
  rw [extra_zero] at h'
  linarith

lemma slope_control (h : M.Gap t δ b a u Δ) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hlarge : 32 * (M.C b b + Δ) ≤ δ) : u ≤ 1 / 2 := by
  refine small_tangent hδ hlarge h.near_zero ?_
  rw [extra_identity]
  linarith [M.energy_nonneg (a := a) (b := b) (u := u) ht]

lemma scalar (h : M.Gap t δ b a u Δ) (ht : 0 ≤ t) (hδ : 0 < δ) :
    ridge δ (t * M.D a a) - tangent δ u (t * M.D a a) ≤ Δ := by
  obtain ⟨u', hu', hu'', he⟩ := tangent_exact hδ (mul_nonneg ht (M.D_nonneg a))
  have hh := h a u' hu' hu''
  rw [extra, extra, he] at hh
  linarith

lemma vector (h : M.Gap t δ b a u Δ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (x : Q → ℝ) (s : ℝ) :
    2 * s * M.direction t b a u x - s ^ 2 * M.quadratic t u x ≤ Δ := by
  rw [← M.extra_perturb (δ := δ)]
  exact h _ _ hu hu'

end Gap

end Cerny.Phase.Rows
