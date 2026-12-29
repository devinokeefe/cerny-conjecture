module

public import Cerny.FourThreshold

/-!
# Simultaneous counts (21). Changes of suffix

The selector defining the chart is part of the invariance hypothesis.
The fixed suffix need not preserve the starting chart.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset
open scoped Classical

variable {n : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {a D : List ι} {X : Finset (Fin n)}
    {U V W : Submodule R (Fin n → R)} {s : ℕ}

/-- Stability for words ending with the specified selector. -/
def Stable (A : DFA ι (Fin n)) (a : List ι) (W : Submodule R (Fin n → R)) : Prop :=
  ∀ v, ∀ b ∈ W, push R A (v++a) b ∈ W

theorem stable_null (R : Type*) [Field R] (A : DFA ι (Fin n)) (a D : List ι) :
    Stable A a (null R A (A.fullImage a) D) := by
  intro v b hb
  exact null_push hb ((A.act_subset_fullImage _ _).trans (A.fullImage_append_subset v a))

theorem Stable.cut (hw : Stable A a W) (s : ℕ) : Stable A a (cut W s) :=
  fun v => cut_push (hw v) s

theorem Stable.sup (hv : Stable A a V) (hw : Stable A a W) : Stable A a (V ⊔ W) := by
  intro u b hb
  obtain ⟨v,hv',w,hw',rfl⟩ := Submodule.mem_sup.mp hb
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hv u v hv',_,hw u w hw',rfl⟩

theorem Stable.suffix (hw : Stable A a W) (w : List ι) :
    Stable A (a++w) (W.map (push R A w)) := by
  rintro v _ ⟨b,hb,rfl⟩
  refine ⟨_,hw (w++v) b hb,?_⟩
  simp only [push_append]

theorem cut_idem (W : Submodule R (Fin n → R)) (s : ℕ) :
    cut (cut W s) s = cut W s := by
  apply le_antisymm (cut_le _ _)
  apply Submodule.span_le.mpr
  rintro b ⟨hb,hs⟩
  exact mem_cut (mem_cut hb hs) hs

theorem cut_map (hw : cut W s = W) (A : DFA ι (Fin n)) (w : List ι) :
    cut (W.map (push R A w)) s = W.map (push R A w) := by
  apply le_antisymm (cut_le _ _)
  rintro _ ⟨b,hb,rfl⟩
  have h : ∀ b ∈ W, push R A w b ∈ W.map (push R A w) := fun b hb => ⟨b,hb,rfl⟩
  exact cut_push h s b (by rwa [hw])

theorem null_suffix (hw : W ≤ null R A X D) (w : List ι) :
    W.map (push R A w) ≤ null R A (A.act X w) D := by
  rintro _ ⟨b,hb,rfl⟩
  exact null_push (hw hb) Subset.rfl

/-- The suffix can be any word t. The new chart is the full image
of the original selector followed by t. -/
theorem cut_suffix (R : Type*) [Field R] (A : DFA ι (Fin n)) (a D t : List ι) (s : ℕ) :
    let W := (cut (null R A (A.fullImage a) D) s).map (push R A t)
    Stable A (a++t) W ∧ cut W s = W ∧ W ≤ null R A (A.fullImage (a++t)) D := by
  refine ⟨((stable_null R A a D).cut s).suffix t,cut_map (cut_idem ..) A t,?_⟩
  rw [A.fullImage_append]
  exact null_suffix (cut_le _ _) t

end Cerny.Four
