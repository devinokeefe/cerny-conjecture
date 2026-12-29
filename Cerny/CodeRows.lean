module

public import Cerny.CorrectionScore
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integral corrections, §§7 and 8.1

Support, ℓ¹ contraction, and selection of a single exceptional set for
a family of sparse integral rows lying in a fixed small subspace.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ α : Type*} [Fintype σ]

/-- Coordinates on which a row is not zero. -/
def rowSupport (e : σ → ℝ) : Finset σ := Finset.univ.filter fun x => e x ≠ 0

@[simp] theorem mem_rowSupport {e : σ → ℝ} {x : σ} :
    x ∈ rowSupport e ↔ e x ≠ 0 := by simp [rowSupport]

theorem support_subset_iff {e : σ → ℝ} {X : Finset σ} :
    rowSupport e ⊆ X ↔ ∀ x, x ∉ X → e x = 0 := by
  constructor
  · intro h x hx
    exact Classical.byContradiction fun hn => hx (h (mem_rowSupport.mpr hn))
  · intro h x hx
    exact Classical.byContradiction fun hn => mem_rowSupport.mp hx (h x hn)

/-- B8.1.1. An integral row of bounded absolute mass has few marked coordinates. -/
theorem IntegralRow.card_support {e : σ → ℝ} (he : IntegralRow e) :
    ((rowSupport e).card : ℝ) ≤ massAbs e := by
  rw [rowSupport, ← Finset.sum_boole, massAbs]
  apply Finset.sum_le_sum
  intro x _
  split
  · rename_i hx
    obtain ⟨z, hz⟩ := he x
    have hn : z ≠ 0 := by
      intro h0
      exact hx (by simp [hz, h0])
    rw [hz]
    exact_mod_cast Int.one_le_abs hn
  · exact abs_nonneg _

/-- B8.1.2. Differences have at most the sum of the absolute masses. -/
theorem massAbs_sub_le (a b : σ → ℝ) : massAbs (a - b) ≤ massAbs a + massAbs b := by
  rw [massAbs, massAbs, massAbs, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using abs_sub_le (a i) 0 (b i)

theorem score_le_massAbs_sq (e : σ → ℝ) : score e ≤ massAbs e ^ 2 := by
  calc
    _ ≤ ∑ i, |e i| * massAbs e := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (abs_le_massAbs e i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, sq]; rfl

/-- B8.1.3. The score of a bounded integral row is a bounded natural number. -/
theorem IntegralRow.score_nat {e : σ → ℝ} (he : IntegralRow e) {M : ℕ}
    (hm : massAbs e ≤ (M : ℝ)) :
    ∃ t : ℕ, t ≤ M ^ 2 ∧ score e = (t : ℝ) := by
  choose z hz using he
  let t := ∑ x, (z x).natAbs ^ 2
  have hscore : score e = (t : ℝ) := by
    simp [t, score, hz, sq_abs]
  refine ⟨t, ?_, hscore⟩
  have h : (t : ℝ) ≤ (M : ℝ) ^ 2 := by
    rw [← hscore]
    exact (score_le_massAbs_sq e).trans (pow_le_pow_left₀ (massAbs_nonneg _) hm _)
  exact_mod_cast h

variable [DecidableEq σ]

def restrictRow (Y : Finset σ) (e : σ → ℝ) (x : σ) : ℝ :=
  if x ∈ Y then e x else 0

omit [Fintype σ] in
theorem IntegralRow.restrict {e : σ → ℝ} (he : IntegralRow e) (Y : Finset σ) :
    IntegralRow (restrictRow Y e) := by
  intro x
  unfold restrictRow
  split
  · exact he x
  · exact ⟨0, by simp⟩

theorem massAbs_restrict_le (Y : Finset σ) (e : σ → ℝ) :
    massAbs (restrictRow Y e) ≤ massAbs e := by
  apply Finset.sum_le_sum
  intro x _
  unfold restrictRow
  split <;> simp

/-- B8.1.4. Deterministic row transport is an ℓ¹ contraction. -/
theorem massAbs_push_le (A : DFA α σ) (w : List α) (e : σ → ℝ) :
    massAbs (A.pushRow w e) ≤ massAbs e := by
  simp only [massAbs, DFA.pushRow_apply]
  calc
    _ ≤ ∑ y, ∑ x, |if A.evalFrom x w = y then e x else 0| :=
      Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (A.evalFrom x w)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp

/-- B8.1.5. For an arbitrary family, the exceptional set is fixed *before*
choosing its member. -/
theorem exists_common_support (F : Set (σ → ℝ)) (V : Submodule ℝ (σ → ℝ))
    (hV : ∀ e ∈ F, e ∈ V) {M : ℕ}
    (hM : ∀ e ∈ F, IntegralRow e ∧ massAbs e ≤ (M : ℝ)) :
    ∃ I : Finset σ, I.card ≤ finrank ℝ V * M ∧ ∀ e ∈ F, rowSupport e ⊆ I := by
  classical
  obtain ⟨s, hsub, hcard, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ F
  refine ⟨s.biUnion rowSupport, ?_, ?_⟩
  · have hle : Submodule.span ℝ F ≤ V := Submodule.span_le.mpr hV
    refine (Finset.card_biUnion_le_card_mul s rowSupport M ?_).trans ?_
    · intro e he
      obtain ⟨hint, hm⟩ := hM e (hsub he)
      exact_mod_cast hint.card_support.trans hm
    · rw [hcard]
      exact Nat.mul_le_mul_right _ (Submodule.finrank_mono hle)
  · intro e he
    apply support_subset_iff.mpr
    intro x hx
    have he' : e ∈ Submodule.span ℝ (s : Set (σ → ℝ)) := by
      rw [hspan]
      exact Submodule.subset_span he
    clear he
    induction he' using Submodule.span_induction with
    | mem f hf =>
      by_contra hn
      exact hx (Finset.mem_biUnion.mpr ⟨f, hf, mem_rowSupport.mpr hn⟩)
    | zero => rfl
    | add f g _ _ hf hg => simp [hf, hg]
    | smul a f _ hf => simp [hf]

/-- Subspace of rows supported on I. -/
def supportSpace (I : Finset σ) : Submodule ℝ (σ → ℝ) where
  carrier := {e | ∀ x, x ∉ I → e x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx, hb x hx]
  smul_mem' := by
    intro c a ha x hx
    simp [ha x hx]

omit [DecidableEq σ] in
@[simp] theorem mem_supportSpace {I : Finset σ} {e : σ → ℝ} :
    e ∈ supportSpace I ↔ rowSupport e ⊆ I := support_subset_iff.symm

theorem finrank_supportSpace_le (I : Finset σ) :
    finrank ℝ (supportSpace I) ≤ I.card := by
  let r : (σ → ℝ) →ₗ[ℝ] (↥I → ℝ) :=
    { toFun := fun a x => a x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective (r.comp (supportSpace I).subtype) := by
    intro a b h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ I
    · exact congrFun h ⟨x, hx⟩
    · exact (a.property x hx).trans (b.property x hx).symm
  simpa only [finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi

end Cerny
