module

public import Cerny.CodeAffine

/-!
# Case B, §7.4. Dimension of the rounded code

The second check map fixes every rounded row exactly. Subtracting its weak
linear part gives an injection into the space of strong outputs plus the
one constant vector.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ : Type*} [Fintype σ]

/-- B7.4.1. Fixed points of an affine map lie in a single subspace
of dimension at most one plus twice the squared Frobenius norm, rounded up. -/
theorem Code.fixed_subspace (D : σ → σ → ℝ) (q : σ → ℝ)
    {m : ℕ} (h : 2 * Code.energy D ≤ (m : ℝ)) :
    ∃ V : Submodule ℝ (σ → ℝ), finrank ℝ V ≤ m + 1 ∧
      ∀ b, q + Code.act D b = b → b ∈ V := by
  obtain ⟨W, E, hw, hdiff, hweak⟩ := Code.exists_truncation D (1/2) (m := m)
    (by norm_num) (by linarith)
  let J : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) := LinearMap.id - Code.act E
  have hj : Function.Injective J := by
    intro b₁ b₂ hsame
    apply sub_eq_zero.mp
    let b := b₁ - b₂
    have hb : J b = 0 := by rw [show b = b₁ - b₂ from rfl, map_sub, hsame, sub_self]
    change b - Code.act E b = 0 at hb
    have he := hweak b
    rw [← sub_eq_zero.mp hb] at he
    exact zero_of_score_nonpos (f := b) (by linarith)
  let Z := W ⊔ Submodule.span ℝ {q}
  let V := Z.comap J
  let j : V →ₗ[ℝ] Z := (J.comp V.subtype).codRestrict Z (fun b => b.property)
  have hi : Function.Injective j := by
    intro a b he
    exact Subtype.ext (hj (congrArg Subtype.val he))
  refine ⟨V, (LinearMap.finrank_le_finrank_of_injective hi).trans ?_, ?_⟩
  · exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add hw (Code.span_singleton_dim q))
  · intro b hb
    change b - Code.act E b ∈ Z
    have he : b - Code.act E b = (Code.act D b - Code.act E b) + q := by
      conv => lhs; lhs; rw [← hb]
      abel
    rw [he]
    exact Submodule.add_mem_sup (hdiff b) (Submodule.mem_span_singleton_self _)

namespace Checks

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq σ]
    {F : Cells Ω σ ι} {d : FiniteLaw Ω}
    {X Y : Finset σ} {γ H : ℝ} {w : Ω → σ → ℝ}
    (h : Checks F d X Y γ w) {b : σ → ℝ}

/-- Exact calibration at every active root. -/
def Calibrated (F : Cells Ω σ ι) (w : Ω → σ → ℝ) (b : σ → ℝ) : Prop :=
  ∀ i x, w i x ≠ 0 → ∀ t, F.hit i t x → F.read i t b = 1

include h

theorem fixed (hs : rowSupport b ⊆ X) (hb : Calibrated F w b) :
    setRow Y + Code.act (F.update d w X) b = b := by
  apply sub_eq_zero.mp
  funext x
  rw [h.affine_error hs]
  have hzero (i : Ω) : w i x * (1 - ∑ y, b y * F.joint i x y) = 0 := by
    by_cases hw : w i x = 0
    · rw [hw, zero_mul]
    obtain ⟨t, ht⟩ := F.exists_hit (h.retained i x hw)
    simp only [fun y => F.joint_eq_of_hit ht y]
    change w i x * (1 - F.read i t b) = 0
    rw [hb i x hw t ht, sub_self, mul_zero]
  simp only [hzero, d.mean_const, Pi.zero_apply]

/-- B7.4.2. Dimension from a second set of active terminal checks. -/
theorem calibrated_span {m : ℕ} (hγ : 0 ≤ γ) (hH : 0 ≤ H)
    (hcell : ∀ i t, F.read i t (setRow X) ≤ H)
    (hm : 2 * ((X \ Y).card + Fintype.card σ * (γ * (2 * H))) ≤ (m : ℝ)) :
    ∃ V : Submodule ℝ (σ → ℝ), finrank ℝ V ≤ m + 1 ∧
      ∀ b, rowSupport b ⊆ X → Calibrated F w b → b ∈ V := by
  obtain ⟨V, hV, hfix⟩ := Code.fixed_subspace (F.update d w X) (setRow Y)
    ((mul_le_mul_of_nonneg_left (h.update_energy hγ hH hcell) (by norm_num)).trans hm)
  exact ⟨V, hV, fun b hs hb => hfix b (h.fixed hs hb)⟩

end Checks

end Cerny
