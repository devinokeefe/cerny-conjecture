module

public import Cerny.CorrectionMask
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# S2. Removing an additive loss charge

Use a longest admissible suffix on which the original loss still pays
twice the length price. Its length is at most the additive allowance.
Only the natural number length is maximized. Neither a finite alphabet
nor prefix closure of the constraints is necessary.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse

variable {σ ι Ω : Type*} [DecidableEq σ] [Fintype Ω]
    (A : DFA ι σ) (d : FiniteLaw Ω) (D : Ω → Finset σ)

theorem loss_nonneg (w : List ι) : 0 ≤ loss A d D w :=
  d.mean_nonneg fun i => sub_nonneg.mpr (Nat.cast_le.mpr (A.card_act_le (D i) w))

theorem loss_append (w v : List ι) :
    loss A d D (w ++ v) = loss A d D w + loss A d (fun i => A.act (D i) w) v := by
  unfold loss
  rw [← d.mean_add]
  congr 1
  funext i
  rw [A.act_append]
  ring

/-- S2(10a). An elementary replacement for optimizing the affine price.
The score F need not be monotone. -/
theorem stable_tail (R : List ι → Prop) (F : List ι → ℝ) {p C : ℝ}
    (hp : 0 < p) (hr : R []) (h0 : 0 ≤ F [])
    (hf : ∀ v : List ι, R v → F v ≤ p * (C + v.length)) :
    ∃ f : List ι, R f ∧ (f.length : ℝ) ≤ C ∧
      ∀ v : List ι, R (f ++ v) → F (f ++ v) ≤ F f + 2 * p * v.length := by
  classical
  let K := fun k : ℕ => ∃ f : List ι, f.length = k ∧ R f ∧ 2 * p * f.length ≤ F f
  have hk : K 0 := ⟨[], rfl, hr, by simpa using h0⟩
  have hbound {k : ℕ} (h : K k) : (k : ℝ) ≤ C := by
    obtain ⟨w, rfl, hw, hpay⟩ := h
    apply le_of_mul_le_mul_left _ hp
    linarith only [hpay, hf w hw]
  let m := Nat.findGreatest K ⌊C⌋₊
  have hm : K m := Nat.findGreatest_spec (Nat.zero_le _) hk
  have hmax {k : ℕ} (h : K k) : k ≤ m :=
    Nat.le_findGreatest (Nat.le_floor (hbound h)) h
  have hbm := hbound hm
  obtain ⟨f, he, hf', hpay⟩ := hm
  refine ⟨f, hf', he.symm ▸ hbm, ?_⟩
  intro v hv
  by_contra! h
  have hlen : 0 < v.length := by
    by_contra! hv'
    have hnil : v = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv')
    simp [hnil] at h
  have hk' : K (f ++ v).length := by
    refine ⟨f ++ v, rfl, hv, ?_⟩
    rw [List.length_append, Nat.cast_add]
    linarith only [h, hpay]
  have := hmax hk'
  rw [List.length_append] at this
  omega

/-- S2(10b). The repaired mask after appending the tail pays only for
the new physical command, even when that command has arbitrary length. -/
theorem loss_tail (R : List ι → Prop) (t : List ι) {p C : ℝ}
    (hp : 0 < p) (hr : R t)
    (hf : ∀ v : List ι, R v → loss A d D v ≤ p * (C + v.length)) :
    ∃ f : List ι, R (t ++ f) ∧ (f.length : ℝ) ≤ C + t.length ∧
      ∀ v : List ι, R ((t ++ f) ++ v) →
        loss A d (fun i => A.act (D i) (t ++ f)) v ≤ 2 * p * v.length := by
  have hb (v : List ι) (hv : R (t ++ v)) :
      loss A d D (t ++ v) ≤ p * (C + t.length + v.length) := by
    simpa [add_assoc] using hf _ hv
  obtain ⟨f, hr', hl, h⟩ := stable_tail (fun w => R (t ++ w))
    (fun w => loss A d D (t ++ w)) hp (by simpa using hr) (loss_nonneg _ _ _ _) hb
  refine ⟨f, hr', hl, ?_⟩
  intro v hv
  have hh := h v (by simpa only [List.append_assoc] using hv)
  rw [← List.append_assoc, loss_append A d D (t ++ f) v] at hh
  exact le_of_add_le_add_left hh

end Cerny.Sparse
