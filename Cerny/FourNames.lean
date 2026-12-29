module

public import Cerny.FourPrimitive

/-!
# Selector pulses (29)–(30). Finite names of surviving rows

We record the set of maps realized by short returns on which the row
survives. The name space is finite even if the alphabet is infinite.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset
open scoped Classical

variable {n T H : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {a v w : List ι}
    {U : Submodule R (Fin n → R)} {b c : Fin n → R}

abbrev Names (n : ℕ) := Finset (Fin n → Fin n)

def action (A : DFA ι (Fin n)) (v : List ι) (x : Fin n) := A.evalFrom x v

theorem push_action (h : action A w = action A v) (b : Fin n → R) :
    push R A w b = push R A v b := by
  funext x
  have hh (y : Fin n) : A.evalFrom y w = A.evalFrom y v := congrFun h y
  simp only [push_apply,hh]

def name (A : DFA ι (Fin n)) (a : List ι) (U : Submodule R (Fin n → R))
    (T : ℕ) (b : Fin n → R) : Names n :=
  univ.filter fun f => ∃ v, (v++a).length ≤ T ∧ action A (v++a) = f ∧ push R A (v++a) b ∉ U

theorem mem_name (h : (v++a).length ≤ T) :
    action A (v++a) ∈ name A a U T b ↔ push R A (v++a) b ∉ U := by
  constructor
  · intro hh
    obtain ⟨w,_,he,hv⟩ := (mem_filter.mp hh).2
    rwa [push_action he] at hv
  · exact fun hh => mem_filter.mpr ⟨mem_univ _,v,h,rfl,hh⟩

theorem name_eq : name A a U T b = name A a U T c ↔
    ∀ v, (v++a).length ≤ T → (push R A (v++a) b ∈ U ↔ push R A (v++a) c ∈ U) := by
  constructor
  · intro h v hv
    apply not_iff_not.mp
    rw [← mem_name hv,← mem_name hv,h]
  intro h
  ext f
  simp only [name,mem_filter,mem_univ,true_and]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  rw [h v hv]

theorem name_after (h : name A a U T b = name A a U T c)
    (hw : w.length + H ≤ T) :
    name A a U H (push R A w b) = name A a U H (push R A w c) := by
  apply name_eq.mpr
  intro v hv
  rw [← push_append,← push_append,← List.append_assoc]
  apply name_eq.mp h
  rw [List.append_assoc,List.length_append]
  omega

theorem name_mono (h : name A a U T b = name A a U T c) (ht : H ≤ T) :
    name A a U H b = name A a U H c :=
  name_eq.mpr (fun v hv => name_eq.mp h v (hv.trans ht))

end Cerny.Four
