module

public import Cerny.CorrectionDomain
public import Mathlib.Data.Set.Finite.Basic

/-!
# Case B, §8.1. Common transport for the integral code

The exceptional set is chosen for each return before the input mask.
Selecting a section bounds the number of bad origins without requiring
a separate uniform bound on the sizes of the return fibres.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ α : Type*}

/-- The fibre containing x meets X at x alone. -/
def UniqueOrigin (X : Finset σ) (g : σ → σ) (x : σ) : Prop :=
  ∀ y ∈ X, g y = g x → y = x

/-- B8.1.8. Remove nonsingletons and origins landing in D in a single step. -/
theorem remove_bad_origins [DecidableEq σ] (X D : Finset σ) (g : σ → σ) :
    ∃ I : Finset σ, I.card ≤ 2 * (X.card - (X.image g).card) + D.card ∧
      ∀ x ∈ X, x ∉ I → UniqueOrigin X g x ∧ g x ∉ D := by
  have hs : Set.SurjOn g (X : Set σ) (X.image g) := by
    intro y hy
    exact Finset.mem_image.mp hy
  obtain ⟨R, hR, hinj, himage⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (X : Set σ) (X.image g) hs
  let U := X \ R
  let Z := U.image g ∪ D
  let T := R.filter (fun x => g x ∈ Z)
  have hT : T ⊆ R := Finset.filter_subset _ _
  have hTZ : T.image g ⊆ Z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hx).2
  have hcard : T.card ≤ U.card + D.card := by
    rw [← Finset.card_image_iff.mpr (hinj.mono (show (T : Set σ) ⊆ R from hT))]
    exact (Finset.card_le_card hTZ).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
  have hU : U.card = X.card - (X.image g).card := by
    change (X \ R).card = _
    rw [Finset.card_sdiff_of_subset (show R ⊆ X from hR), ← himage,
      Finset.card_image_iff.mpr hinj]
  refine ⟨U ∪ T, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  intro x hx hxt
  have hxR : x ∈ R := Classical.byContradiction fun hn =>
    hxt (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hn⟩))
  have hxZ : g x ∉ Z := fun hz =>
    hxt (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxR, hz⟩))
  refine ⟨?_, fun hd => hxZ (Finset.mem_union_right _ hd)⟩
  intro y hy heq
  by_cases hyR : y ∈ R
  · exact hinj hyR hxR heq
  · exact (hxZ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyR⟩, heq⟩))).elim

variable [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {X : Finset σ} {e : σ → ℝ} {w : List α}

/-- B8.1.9. Evaluation at a surviving origin. -/
theorem pushRow_at_unique (hs : rowSupport e ⊆ X) {x : σ}
    (hu : UniqueOrigin X (fun y => A.evalFrom y w) x) :
    A.pushRow w e (A.evalFrom x w) = e x := by
  rw [DFA.pushRow_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    split
    · rename_i he
      exact support_subset_iff.mp hs y fun h => hy (hu y h he)
    · rfl
  · simp

/-- The algebraic portion of the conclusion of §7. The correction is a
function of the row alone, independent of its witness word. -/
structure IntegralCode (X : Finset σ) (valid : (σ → ℝ) → Prop) (M : ℕ)
    (err : (σ → ℝ) → σ → ℝ) (V : Submodule ℝ (σ → ℝ)) : Prop where
  support : ∀ S, valid S → rowSupport (err S) ⊆ X
  integral : ∀ S, valid S → IntegralRow (err S)
  mass : ∀ S, valid S → massAbs (err S) ≤ (M : ℝ)
  code : ∀ S, valid S → S - err S ∈ V

variable {valid : (σ → ℝ) → Prop} {M : ℕ} {err : (σ → ℝ) → σ → ℝ}
    {V : Submodule ℝ (σ → ℝ)}

/-- B8.1.10. Simultaneous transport of the errors of *all* eligible masks
through a prescribed word, with an explicit exceptional count. -/
theorem IntegralCode.transport (h : IntegralCode X valid M err V)
    (A : DFA α σ) (w : List α) :
    ∃ I : Finset σ, I.card ≤ 2 * (X.card - (A.act X w).card) +
        (2 * finrank ℝ V) * (2 * M) ∧
      ∀ x ∈ X, x ∉ I → UniqueOrigin X (fun y => A.evalFrom y w) x ∧
        ∀ S, valid S → valid (A.pushRow w S) →
          err (A.pushRow w S) (A.evalFrom x w) = err S x := by
  let F : Set (σ → ℝ) := {e | ∃ S, valid S ∧ valid (A.pushRow w S) ∧
    e = err (A.pushRow w S) - A.pushRow w (err S)}
  let W := V.map (A.pushRow w) ⊔ V
  have hW : finrank ℝ W ≤ 2 * finrank ℝ V := by
    have hm := Submodule.finrank_map_le (A.pushRow w) V
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)
  have hspan : ∀ a ∈ F, a ∈ W := by
    rintro a ⟨S, hs, hs', rfl⟩
    have hleft : A.pushRow w (S - err S) ∈ W :=
      (show V.map (A.pushRow w) ≤ W from le_sup_left) ⟨_, h.code S hs, rfl⟩
    have hright : A.pushRow w S - err (A.pushRow w S) ∈ W :=
      (show V ≤ W from le_sup_right) (h.code _ hs')
    have hid : err (A.pushRow w S) - A.pushRow w (err S) =
        A.pushRow w (S - err S) - (A.pushRow w S - err (A.pushRow w S)) := by
      rw [map_sub, sub_sub_sub_cancel_left]
    rw [hid]
    exact W.sub_mem hleft hright
  have hm : ∀ a ∈ F, IntegralRow a ∧ massAbs a ≤ ((2*M : ℕ) : ℝ) := by
    rintro a ⟨S, hs, hs', rfl⟩
    refine ⟨(h.integral _ hs').sub ((h.integral _ hs).push A w),
      (massAbs_sub_le _ _).trans ?_⟩
    have hm₁ := h.mass _ hs'
    have hm₂ := (massAbs_push_le A w (err S)).trans (h.mass _ hs)
    push_cast
    linarith
  obtain ⟨D, hD, hsupp⟩ := exists_common_support F W hspan hm
  obtain ⟨I, hI, hgood⟩ := remove_bad_origins X D (fun y => A.evalFrom y w)
  refine ⟨I, hI.trans (Nat.add_le_add_left (hD.trans (Nat.mul_le_mul_right _ hW)) _), ?_⟩
  intro x hx hi
  obtain ⟨hu, hmiss⟩ := hgood x hx hi
  refine ⟨hu, ?_⟩
  intro S hs hs'
  have h0 := support_subset_iff.mp
    (hsupp _ ⟨S, hs, hs', rfl⟩) _ hmiss
  rw [Pi.sub_apply, pushRow_at_unique (h.support S hs) hu] at h0
  exact sub_eq_zero.mp h0

/-- B8.1.11. Removing error entries off Y costs at most one extra dimension per
removed coordinate. -/
theorem IntegralCode.restrict (h : IntegralCode X valid M err V) (Y : Finset σ) :
    IntegralCode X valid M (fun S => restrictRow Y (err S))
      (V ⊔ supportSpace (X \ Y)) := by
  refine ⟨?_, fun S hs => (h.integral _ hs).restrict Y,
    fun S hs => (massAbs_restrict_le _ _).trans (h.mass _ hs), ?_⟩
  · intro S hs
    apply support_subset_iff.mpr
    intro x hx
    simp [restrictRow, support_subset_iff.mp (h.support S hs) x hx]
  · intro S hs
    have hdiff : err S - restrictRow Y (err S) ∈ supportSpace (X \ Y) := by
      rw [mem_supportSpace, support_subset_iff]
      intro x hx
      by_cases hxy : x ∈ Y
      · simp [restrictRow, hxy]
      · have hxX : x ∉ X := fun hmem => hx (Finset.mem_sdiff.mpr ⟨hmem, hxy⟩)
        simp [restrictRow, hxy, support_subset_iff.mp (h.support _ hs) x hxX]
    have hid : S - restrictRow Y (err S) =
        (S - err S) + (err S - restrictRow Y (err S)) := by
      rw [sub_add_sub_cancel]
    rw [hid]
    exact Submodule.add_mem_sup (h.code _ hs) hdiff

theorem restricted_space_bound (V : Submodule ℝ (σ → ℝ)) (X Y : Finset σ) :
    finrank ℝ (V ⊔ supportSpace (X \ Y) : Submodule ℝ (σ → ℝ)) ≤ finrank ℝ V + (X \ Y).card := by
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left (finrank_supportSpace_le _) _)

/-- B8.1.12. A word with singleton fibres at each mark preserves the full score. -/
theorem score_push_of_unique (A : DFA α σ) (w : List α) (hX : rowSupport e ⊆ X)
    (h : ∀ x ∈ rowSupport e, UniqueOrigin X (fun y => A.evalFrom y w) x) :
    score (A.pushRow w e) = score e := by
  simp only [score, sq]
  rw [DFA.pushRow_pairing]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : e x = 0
  · simp [hx]
  · rw [pushRow_at_unique hX (h _ (mem_rowSupport.mpr hx))]

omit [DecidableEq σ] in
theorem zero_of_score_nonpos {f : σ → ℝ} (h : score f ≤ 0) : f = 0 := by
  funext x
  have hx : (f x)^2 ≤ score f := Finset.single_le_sum
    (f := fun y => (f y)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  exact sq_eq_zero_iff.mp (le_antisymm (hx.trans h) (sq_nonneg _))

/-- B8.1.13. If all old marks retain their values and the score cannot grow,
no new mark can have appeared. -/
theorem push_eq_of_maximal (A : DFA α σ) (w : List α) (hX : rowSupport e ⊆ X)
    {f : σ → ℝ} (hscore : score f ≤ score e)
    (h : ∀ x ∈ rowSupport e, UniqueOrigin X (fun y => A.evalFrom y w) x ∧
      f (A.evalFrom x w) = e x) :
    f = A.pushRow w e ∧ score f = score e := by
  have hs := score_push_of_unique A w hX (fun x hx => (h x hx).1)
  have hp : ∑ y, A.pushRow w e y * f y = score e := by
    rw [DFA.pushRow_pairing, score]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : e x = 0
    · simp [hx]
    · rw [(h x (mem_rowSupport.mpr hx)).2, sq]
  have hd : score (f - A.pushRow w e) ≤ 0 := by
    rw [score_sub, hs, hp]
    linarith
  have h0 := sub_eq_zero.mp (zero_of_score_nonpos hd)
  exact ⟨h0, by rw [h0, hs]⟩

end Cerny

