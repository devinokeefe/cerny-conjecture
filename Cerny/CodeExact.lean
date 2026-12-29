module

public import Cerny.CodeRound

/-!
# Case B, §7.3. Exact readings on the common remaining cells

A cell meeting any omitted input is discarded. All other cell errors
after rounding are integers of magnitude strictly below one.
-/

@[expose] public section
noncomputable section

namespace Cerny.Cells

variable {σ ι Ω : Type*} [Fintype ι] {F : Cells Ω σ ι}

open scoped Classical in
/-- Cells touched by at least one point of U. -/
def touched (F : Cells Ω σ ι) (i : Ω) (U : Finset σ) : Finset ι :=
  Finset.univ.filter fun t => ∃ x ∈ U, F.hit i t x

theorem mem_touched {i : Ω} {t : ι} {U : Finset σ} :
    t ∈ F.touched i U ↔ ∃ x ∈ U, F.hit i t x := by
  classical
  simp [touched]

/-- B7.3.6. One removed input costs at most one additional terminal cell. -/
theorem card_touched_le (F : Cells Ω σ ι) (i : Ω) (U : Finset σ) :
    (F.touched i U).card ≤ U.card := by
  have h₀ (t : ι) (h : t ∈ F.touched i U) : (1 : ℝ) ≤ ∑ x ∈ U, flag (F.hit i t x) := by
    obtain ⟨x, hx, hit⟩ := mem_touched.mp h
    have he := Finset.single_le_sum (f := fun y => flag (F.hit i t y))
      (fun _ _ => flag_nonneg _) hx
    rwa [flag_of_true hit] at he
  apply (Nat.cast_le (α := ℝ)).mp
  calc
    _ = ∑ _t ∈ F.touched i U, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ F.touched i U, ∑ x ∈ U, flag (F.hit i t x) := Finset.sum_le_sum h₀
    _ ≤ ∑ t, ∑ x ∈ U, flag (F.hit i t x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.sum_nonneg (fun _ _ => flag_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa using Finset.sum_le_sum (s := U) (fun x _ => F.single i x)

variable [Fintype σ] [DecidableEq σ] {X Y : Finset σ} {a b : σ → ℝ}
    {i : Ω} {t : ι} {H θ ε : ℝ}

/-- B7.3.7. A physical cap controls the total rounding error on a
cell avoiding the omitted inputs. -/
theorem read_change (ha : rowSupport a ⊆ X) (hb : rowSupport b ⊆ X)
    (hcap : F.read i t (setRow X) ≤ H) (hmiss : t ∉ F.touched i (X \ Y))
    (hε : 0 ≤ ε) (hdiff : ∀ x ∈ Y, |a x - b x| ≤ ε) :
    |F.read i t a - F.read i t b| ≤ ε * H := by
  rw [← F.read_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcap hε)
  rw [read, read, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro x _
  rw [Pi.sub_apply, abs_mul, abs_of_nonneg (flag_nonneg _)]
  by_cases hx : x ∈ X
  · rw [setRow, ite_eq_left hx, one_mul]
    by_cases hh : F.hit i t x
    · have hy : x ∈ Y := Classical.byContradiction fun hn =>
        hmiss (mem_touched.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hn⟩, hh⟩)
      exact mul_le_mul_of_nonneg_right (hdiff _ hy) (flag_nonneg _)
    · simp [hh]
  · simp [support_subset_iff.mp ha _ hx, support_subset_iff.mp hb _ hx, setRow, hx]

/-- B7.3.8. Rounding is exact on all surviving cells. -/
theorem rounded_read (ha : rowSupport a ⊆ X)
    (hcap : F.read i t (setRow X) ≤ H) (hmiss : t ∉ F.touched i (X \ Y))
    (hε : 0 ≤ ε) (hdiff : ∀ x ∈ Y, |a x - roundRow a x| ≤ ε)
    (hread : |F.read i t a - 1| ≤ θ) (hsmall : ε * H + θ < 1) :
    F.read i t (roundRow a) = 1 := by
  have hd := read_change ha (roundRow_support ha) hcap hmiss hε hdiff
  rw [abs_sub_comm] at hd
  have hlt := (abs_sub_le (F.read i t (roundRow a)) (F.read i t a) 1).trans_lt
    ((add_le_add hd hread).trans_lt hsmall)
  obtain ⟨z, hz⟩ := F.read_integral (roundRow_integral a) i t
  rw [hz] at hlt ⊢
  have hi : |z - 1| < 1 := by exact_mod_cast hlt
  have he : z - 1 = 0 := Classical.byContradiction fun hn =>
    (not_lt_of_ge (Int.one_le_abs hn)) hi
  exact_mod_cast sub_eq_zero.mp he

end Cerny.Cells
