module

public import Cerny.FourNames

/-!
# Simultaneous counts (41). Transport and shortening of names

A shorter future name is read directly from the set of transformations
encoded by the earlier name. On a detector horizon, the empty target
name is exactly the symbol for rows sent to the small subspace.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset
open scoped Classical

variable {n B d t T H : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {a J v g : List ι} {Y : Finset (Fin n)}
    {W U : Submodule R (Fin n → R)} {b : Fin n → R}

def translate (A : DFA ι (Fin n)) (a g : List ι) (H : ℕ) (i : Names n) : Names n :=
  univ.filter fun f => (∃ v, (v++a).length ≤ H ∧ action A (v++a) = f) ∧
    f ∘ action A g ∈ i

theorem translate_name (h : g.length + H ≤ T) (b : Fin n → R) :
    translate A a g H (name A a U T b) = name A a U H (push R A g b) := by
  have hm (v : List ι) (hv : (v++a).length ≤ H) :
      action A (v++a) ∘ action A g ∈ name A a U T b ↔
        push R A (v++a) (push R A g b) ∉ U := by
    have he : action A (v++a) ∘ action A g = action A (g++v++a) := by
      funext x
      simp only [Function.comp_apply,action,DFA.evalFrom_of_append]
    have hl : (g++v++a).length ≤ T := by
      rw [List.append_assoc,List.length_append]
      omega
    rw [he, mem_name hl, List.append_assoc,push_append]
  ext f
  rw [translate,mem_filter]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,hh⟩
    exact (mem_name hv).mpr ((hm v hv).mp hh)
  · intro hh
    obtain ⟨v,hv,rfl,hb⟩ := (mem_filter.mp hh).2
    exact ⟨mem_univ _,⟨v,hv,rfl⟩,(hm v hv).mpr hb⟩

theorem name_dead (hw : Stable A a U) (hb : b ∈ U) (T : ℕ) :
    name A a U T b = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨v,_,_,hne⟩ := (mem_filter.mp hf).2
  exact hne (hw v _ hb)

theorem Detector.empty_iff (u : Detector A Y a W U J B d t)
    (h : n+a.length+J.length ≤ T) (hb : b ∈ W) :
    name A a U T b = ∅ ↔ b ∈ U := by
  refine ⟨?_,fun hu => name_dead u.maximal.stable hu T⟩
  intro he
  by_contra hne
  obtain ⟨v,hv,ht⟩ := u.test b hb hne
  obtain ⟨r,hr⟩ := u.ends
  rw [hr,← List.append_assoc] at ht
  have hl : (v++a++r++a).length ≤ T := by
    rw [hr,List.length_append] at h
    simp only [List.length_append]
    omega
  have hx := (mem_name hl).mpr ht
  rw [he] at hx
  exact notMem_empty _ hx

end Cerny.Four
