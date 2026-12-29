module

public import Cerny.PhaseDiffuseGrowth

/-!
# G7. Exact finite threshold probes

Weights are the gaps between successive distinct matrix entries and
the cap. A threshold index thus takes only quadratically many values.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

namespace Cuts

theorem sum_below {S : Finset ℝ} (w : ℝ → ℝ)
    (he : ∀ t ∈ S, ∑ x ∈ S, w x * flag (x ≤ t) = t) {t : ℝ}
    (ht : t ∈ S) (h : ∀ x ∈ S, x ≤ t) : ∑ x ∈ S, w x = t := by
  apply (sum_congr rfl ?_).trans (he _ ht)
  intro x hx
  rw [flag_of_true (h x hx), mul_one]

theorem weights (S : Finset ℝ) (hs : ∀ x ∈ S, 0 ≤ x) :
    ∃ w : ℝ → ℝ, (∀ x ∈ S, 0 ≤ w x) ∧
      ∀ t ∈ S, ∑ x ∈ S, w x * flag (x ≤ t) = t := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a S ha ih =>
    have h₀ : 0 ≤ a := hs _ (mem_insert_self ..)
    have hn : a ∉ S := fun h => lt_irrefl _ (ha a h)
    obtain ⟨w, hw, he⟩ := ih (fun x hx => hs _ (mem_insert_of_mem hx))
    have hsum : ∑ x ∈ S, w x ≤ a := by
      rcases S.eq_empty_or_nonempty with h|h
      · simpa [h] using h₀
      have hm := S.max'_mem h
      exact (sum_below w he hm (fun x hx => S.le_max' x hx)).trans_le (ha _ hm).le
    let w' := fun x => if x = a then a - ∑ y ∈ S, w y else w x
    have hw' (x : ℝ) (hx : x ∈ S) : w' x = w x := ite_eq_right (ha x hx).ne
    have hw₀ : w' a = a - ∑ y ∈ S, w y := ite_eq_left rfl
    refine ⟨w', ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · rw [hw₀]; exact sub_nonneg.mpr hsum
      rw [hw' _ h]
      exact hw _ h
    intro t ht
    rw [sum_insert hn, hw₀, sum_congr (s₁ := S) rfl (fun x hx =>
      congrArg (fun z => z * flag (x ≤ t)) (hw' x hx))]
    rcases mem_insert.mp ht with rfl | h
    · rw [flag_of_true le_rfl, mul_one]
      rw [sum_congr (s₁ := S) rfl (fun x hx =>
        show w x * flag (x ≤ t) = w x by rw [flag_of_true (ha _ hx).le, mul_one])]
      ring
    rw [flag_of_false (not_le.mpr (ha t h)), mul_zero, zero_add, he _ h]

theorem law {r : ℝ} (hr : 0 < r) (S : Finset ℝ) (hs : ∀ x ∈ S, 0 ≤ x)
    (ht : r ∈ S) (hu : ∀ x ∈ S, x ≤ r) :
    ∃ p : FiniteLaw ↥S, ∀ t ∈ S, p.prob (fun x => x.val ≤ t) = t / r := by
  obtain ⟨w, hw, he⟩ := weights S hs
  have hn := sum_below w he ht hu
  let p : FiniteLaw ↥S := {
    wt := fun x => w x.val / r
    nonneg := fun x => div_nonneg (hw _ x.property) hr.le
    sum_eq_one := by
      rw [← sum_div, sum_coe_sort S w, hn, div_self hr.ne'] }
  refine ⟨p, ?_⟩
  intro t hm
  simp only [FiniteLaw.prob, FiniteLaw.mean, p, div_mul_eq_mul_div]
  rw [← sum_div, sum_coe_sort S (fun x => w x * flag (x ≤ t)), he t hm]

theorem mismatch {r : ℝ} {S : Finset ℝ} (p : FiniteLaw ↥S)
    (hp : ∀ t ∈ S, p.prob (fun x => x.val ≤ t) = t / r)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    p.prob (fun x => (x.val ≤ a) ≠ (x.val ≤ b)) = |a-b| / r := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm]
    simp_rw [show ∀ x : ↥S, (x.val ≤ a) ≠ (x.val ≤ b) ↔ (x.val ≤ b) ≠ (x.val ≤ a)
      from fun _ => ne_comm]
    exact this hb ha (le_of_not_ge h)
  have he (x : ↥S) : flag ((x.val ≤ a) ≠ (x.val ≤ b)) =
      flag (x.val ≤ b) - flag (x.val ≤ a) := by
    by_cases h₁ : x.val ≤ a
    · simp [h₁, h₁.trans h]
    by_cases h₂ : x.val ≤ b <;> simp [h₁,h₂]
  rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, sub_div, ← hp b hb, ← hp a ha]
  simp only [FiniteLaw.prob, he, FiniteLaw.mean_sub]

end Cuts

end Cerny.Diffuse
