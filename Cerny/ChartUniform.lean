module

public import Cerny.ChartLaw
public import Mathlib.Tactic.FieldSimp

/-!
# Case B, Part 6.3. Uniform laws under a nearly full return

Every label in the return image receives the mass of at least one
origin. This gives the full ℓ¹ bound by twice the proportion of
missing labels, first wordwise and then after averaging.
-/

@[expose] public section

noncomputable section

namespace Cerny

variable {σ α Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]

namespace FiniteLaw

theorem lone_of_shared_mass (p q : FiniteLaw σ) (Y : Finset σ) (c : ℝ)
    (hp : ∀ y ∈ Y, c ≤ p.wt y) (hq : ∀ y ∈ Y, c ≤ q.wt y) :
    p.lone q ≤ 2 - 2 * Y.card * c := by
  have he (y : σ) : |p.wt y - q.wt y| ≤
      (p.wt y + q.wt y) - (if y ∈ Y then 2 * c else 0) := by
    by_cases hy : y ∈ Y
    · rw [ite_eq_left hy]
      exact abs_le.mpr ⟨by linarith only [hp y hy], by linarith only [hq y hy]⟩
    rw [ite_eq_right hy]
    exact abs_le.mpr ⟨by linarith only [p.nonneg y], by linarith only [q.nonneg y]⟩
  apply (Finset.sum_le_sum (s := Finset.univ) (fun y _ => he y)).trans_eq
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, p.sum_eq_one, q.sum_eq_one,
    ← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

theorem uniform_transport_wt_ge {X : Finset σ} (hX : X.Nonempty)
    (f : σ → σ) {y : σ} (hy : y ∈ X.image f) :
    (X.card : ℝ)⁻¹ ≤ ((uniformOn X hX).transport f).wt y := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have h := Finset.single_le_sum
    (f := fun z => (uniformOn X hX).wt z * flag (f z = f x))
    (fun z _ => mul_nonneg ((uniformOn X hX).nonneg z) (flag_nonneg _)) (Finset.mem_univ x)
  apply le_trans _ h
  simp [uniformOn, hx]

theorem uniform_transport_return {X : Finset σ} (hX : X.Nonempty)
    (f : σ → σ) (hret : X.image f ⊆ X) {D : ℝ}
    (hloss : (X.card : ℝ) - (X.image f).card ≤ D) :
    ((uniformOn X hX).transport f).lone (uniformOn X hX) ≤ 2 * D / X.card := by
  have hp : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  apply (lone_of_shared_mass _ _ (X.image f) (X.card : ℝ)⁻¹
    (fun _ hy => uniform_transport_wt_ge hX f hy)
    (fun _ hy => by simp [uniformOn, hret hy])).trans
  field_simp
  linarith only [hloss]

end FiniteLaw

variable {A : DFA α σ} {X : Finset σ} {D : ℝ}

/-- Each sampled word returns X to X with rank loss at most D. -/
theorem uniform_return (d : FiniteLaw Ω) (W : Ω → List α) (hX : X.Nonempty)
    (hret : ∀ i, A.act X (W i) ⊆ X)
    (hloss : ∀ i, (X.card : ℝ) - (A.act X (W i)).card ≤ D) :
    (A.wordLaw d W (FiniteLaw.uniformOn X hX)).lone (FiniteLaw.uniformOn X hX) ≤
      2 * D / X.card := by
  rw [FiniteLaw.lone_comm, DFA.wordLaw]
  apply (d.lone_mixture_right _ _).trans
  apply d.mean_le
  intro i
  rw [FiniteLaw.lone_comm]
  exact FiniteLaw.uniform_transport_return hX (fun x => A.evalFrom x (W i)) (hret i) (hloss i)

end Cerny
