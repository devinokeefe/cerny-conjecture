module

public import Cerny.FourWidth
public import Cerny.FourCoarsen

/-!
# Simultaneous counts (41). Surviving excursions ending in the activation

The activation w ends in a. An excursion ending in aw sends each
surviving output either into the small subspace or back into the
same output family. This permits comparison of the two rank lists.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module
open scoped Classical

variable {n B H d t s T H' : ℕ} {ι : Type*}
    {A : DFA ι (Fin n)} {a J D w g : List ι} {Y : Finset (Fin n)}
    {U W : Submodule ℚ (Fin n → ℚ)} {b : Fin n → ℚ}

def images (A : DFA ι (Fin n)) (W U : Submodule ℚ (Fin n → ℚ)) (s : ℕ)
    (w : List ι) : Set (Fin n → ℚ) :=
  push ℚ A w '' source A W U s w

theorem images_primitive (hb : b ∈ images A W U s w) : Primitive W U s b := by
  obtain ⟨_,hx,rfl⟩ := hb
  exact hx.2

theorem image_after (u : Detector A Y a W U J B d t) (q : Generated W U s)
    (hw : ∃ v, w = v++a) (hg : g = [] ∨ ∃ v, g = v++(a++w))
    (hb : b ∈ images A W U s w) :
    push ℚ A g b ∈ U ∨ push ℚ A g b ∈ images A W U s w := by
  rcases hg with rfl | ⟨v,rfl⟩
  · exact Or.inr (by rwa [push_nil])
  have hP := images_primitive hb
  rw [← List.append_assoc,push_append]
  have hW := u.stable v b hP.mem
  by_cases h : push ℚ A w (push ℚ A (v++a) b) ∈ U
  · exact Or.inl h
  obtain ⟨r,rfl⟩ := hw
  have hl : push ℚ A (v++a) b ∉ U := fun hz => h (u.maximal.stable r _ hz)
  have hp := hP.survive q hW hl
  exact Or.inr ⟨_,⟨hp,hp.survive q (u.stable r _ hW) h⟩,rfl⟩

def classOutput (A : DFA ι (Fin n)) (a : List ι) (W U : Submodule ℚ (Fin n → ℚ))
    (s : ℕ) (w : List ι) (T : ℕ) (I : Finset (Names n)) :=
  (classSpan A a W U s w T I).map (push ℚ A w)

theorem classOutput_span (A : DFA ι (Fin n)) (a : List ι) (W U : Submodule ℚ (Fin n → ℚ))
    (s : ℕ) (w : List ι) (T : ℕ) (I : Finset (Names n)) :
    classOutput A a W U s w T I =
      Submodule.span ℚ {b | b ∈ images A W U s w ∧ name A a U T b ∈ I} := by
  rw [classOutput,classSpan,joined,Submodule.map_span]
  congr 1
  ext b
  constructor
  · rintro ⟨c,⟨i,hi,hc,he⟩,rfl⟩
    exact ⟨⟨c,hc,rfl⟩,he.symm ▸ hi⟩
  · rintro ⟨⟨c,hc,rfl⟩,he⟩
    exact ⟨c,⟨_,he,hc,rfl⟩,rfl⟩

theorem classOutput_le (A : DFA ι (Fin n)) (a : List ι) (W U : Submodule ℚ (Fin n → ℚ))
    (s : ℕ) (w : List ι) (T : ℕ) (I : Finset (Names n)) :
    classOutput A a W U s w T I ≤ W := by
  rw [classOutput_span]
  exact Submodule.span_le.mpr fun _ hb => (images_primitive hb.1).mem

def inverse {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → κ) (I : Finset κ) : Finset κ :=
  univ.filter fun i => f i ∈ I

theorem classOutput_push (u : Detector A Y a W U J B d t) (q : Generated W U s)
    (hw : ∃ v, w = v++a) (hg : g = [] ∨ ∃ v, g = v++(a++w))
    (hl : g.length + H' ≤ T) (I : Finset (Names n)) :
    (classOutput A a W U s w T (inverse (translate A a g H') I)).map (push ℚ A g) ≤
      classOutput A a W U s w H' I ⊔ U := by
  rw [classOutput_span,classOutput_span]
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro b ⟨hb,hi⟩
  apply Submodule.mem_sup.mpr
  rcases image_after u q hw hg hb with h | h
  · exact ⟨0,Submodule.zero_mem _,_,h,zero_add _⟩
  · have ht := (mem_filter.mp hi).2
    rw [translate_name hl] at ht
    exact ⟨_,Submodule.subset_span (s:={c | c ∈ images A W U s w ∧
      name A a U H' c ∈ I}) ⟨h,ht⟩,0,U.zero_mem,add_zero _⟩

end Cerny.Four
