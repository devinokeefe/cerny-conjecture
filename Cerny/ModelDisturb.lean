module

public import Cerny.ModelGroups
public import Cerny.RecordsModelInput

/-!
# Common linear model (60). The fresh test on an assigned family

After fixing the coefficients each short word has its own bad event.
Only their sum is needed to bound the dimension of the image.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset Stat
open scoped Classical

variable {n K : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {I Z : Finset (Fin n)}
    {W V : Submodule ℚ (Fin n → ℚ)} {α : Fin n → Coef I}
    {D : Submodule ℚ (Feature W)} {w h : List ι} {E : ℝ}

def annihilate (W V : Submodule ℚ (Fin n → ℚ)) : Submodule ℚ (Feature W) :=
  (V.comap W.subtype).dualAnnihilator

theorem annihilate_rank (h : V ≤ W) (hE : (finrank ℚ W:ℝ) ≤ finrank ℚ V + E) :
    (finrank ℚ (annihilate W V):ℝ) ≤ E := by
  have he := (Submodule.equivMapOfInjective W.subtype W.subtype_injective
    (V.comap W.subtype)).finrank_eq
  rw [Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr h] at he
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (V.comap W.subtype)
  rw [he] at hd
  rw [← hd,Nat.cast_add] at hE
  exact (add_le_add_iff_left _).mp hE

theorem fresh_column
    (hv : ∀ b ∈ V, ∑ x ∈ Z, b (A.evalFrom x (h++w)) = 0)
    (he : ∀ x ∈ Z, Err A W α w (A.evalFrom x h) ∈ D) :
    read A W I w (column A Z α h) ∈ annihilate W V ⊔ D := by
  have hz : ∑ x ∈ Z, coord W (A.evalFrom x (h++w)) ∈ annihilate W V := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro b hb
    rw [LinearMap.sum_apply]
    exact hv b.val hb
  have hd := D.sum_mem he
  unfold Err at hd
  rw [sum_sub_distrib,← map_sum] at hd
  simpa only [DFA.evalFrom_of_append,column,sub_sub_cancel] using
    (show (∑ x ∈ Z, coord W (A.evalFrom x (h++w))) -
      ((∑ x ∈ Z, coord W (A.evalFrom (A.evalFrom x h) w)) -
        read A W I w (∑ x ∈ Z, α (A.evalFrom x h))) ∈ annihilate W V ⊔ D from
      Submodule.sub_mem _ (Submodule.mem_sup_left hz) (Submodule.mem_sup_right hd))

theorem fresh_rank {H : Finset (List ι)}
    (hspan : ∀ N : Submodule ℚ (Coef I), (∀ h ∈ H, column A Z α h ∈ N) → ∀ c, c ∈ N)
    (hle : V ≤ W) (hE : (finrank ℚ W:ℝ) ≤ finrank ℚ V + E)
    (bad : List ι → Prop)
    (hgood : ∀ h ∈ H, ¬bad h →
      read A W I w (column A Z α h) ∈ annihilate W V ⊔ D) :
    (projRank W (A.act I w):ℝ) ≤ E + finrank ℚ D + ∑ h ∈ H, flag (bad h) := by
  let B := H.filter bad
  let F := read A W I w
  let U := annihilate W V ⊔ D
  let T := Submodule.span ℚ ((B.image (F ∘ column A Z α)) : Set (Feature W))
  have hb : finrank ℚ T ≤ B.card :=
    (finrank_span_finset_le_card (R:=ℚ) _).trans card_image_le
  have hl : F.range ≤ U ⊔ T := by
    rintro _ ⟨c,rfl⟩
    apply (show ∀ c, F c ∈ U ⊔ T from hspan ((U ⊔ T).comap F) ?_)
    intro h hh
    rw [Submodule.mem_comap]
    by_cases h' : bad h
    · exact Submodule.mem_sup_right (Submodule.subset_span
        (mem_image_of_mem (F ∘ column A Z α) (mem_filter.mpr ⟨hh,h'⟩)))
    exact Submodule.mem_sup_left (hgood h hh h')
  have hdim : projRank W (A.act I w) ≤ finrank ℚ (annihilate W V) + finrank ℚ D + B.card :=
    (read_rank A W I w).trans ((Submodule.finrank_mono hl).trans
      ((Submodule.finrank_add_le_finrank_add_finrank U T).trans
        (add_le_add (Submodule.finrank_add_le_finrank_add_finrank _ _) hb)))
  rw [Sparse.flag_sum]
  exact (Nat.cast_le.mpr hdim).trans (by
    rw [Nat.cast_add,Nat.cast_add]
    exact add_le_add (add_le_add (annihilate_rank hle hE) le_rfl) le_rfl)

end Cerny.Model
