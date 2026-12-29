module

public import Cerny.FourDouble
public import Cerny.FourNames

/-!
# Simultaneous counts (40). Equal survival at a shared live double

If the names disagree, the short test distinguishes the two rows
by actual vanishing. Exact cancellation at the transported double
makes this impossible.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Diffuse
open scoped Classical

variable {n B H d t s T : ℕ} {ι : Type*} {R : Type*} [Field R]
    {A : DFA ι (Fin n)} {a J D v w : List ι} {Y : Finset (Fin n)}
    {x y : Fin n}

theorem Detector.separate {W U : Submodule R (Fin n → R)} {b c : Fin n → R}
    (u : Detector A Y a W U J B d t) (hb : b ∈ W) (hbu : b ∉ U) (hc : c ∈ U) :
    ∃ r : List ι, r.length ≤ n + a.length + J.length ∧
      push R A r b ∈ W ∧ push R A r b ∉ U ∧ push R A r c = 0 := by
  obtain ⟨v,hv,h⟩ := u.test b hb hbu
  refine ⟨v++a++J,by simp only [List.length_append]; omega,?_,h,?_⟩
  · obtain ⟨j,hj⟩ := u.ends
    rw [hj,push_append (v++a)]
    exact u.stable j _ (u.stable v b hb)
  · rw [push_append]
    exact u.kill _ (u.maximal.stable v _ hc)

variable {U W : Submodule ℚ (Fin n → ℚ)} {b c : Fin n → ℚ}

variable (u : Detector A Y a W U J B d t) (q : Generated W U s) (z : Cancels A Y D H)
    (hroom : w.length + T + n + a.length + J.length ≤ 2*H)
    (hc : (cell A Y w y).card = 2)
include u q z hroom hc

theorem double_transfer (hb : b ∈ null ℚ A Y D) (hr : c ∈ null ℚ A Y D)
    (hb' : Primitive W U s (push ℚ A w b)) (hz : push ℚ A w b y ≠ 0)
    (hr' : push ℚ A w c y ≠ 0) (hv : (v++a).length ≤ T)
    (h : push ℚ A (v++a) (push ℚ A w c) ∈ U) :
    push ℚ A (v++a) (push ℚ A w b) ∈ U := by
  by_contra h'
  obtain ⟨r,hl,hm,hu,hk⟩ := u.separate (u.stable v _ hb'.mem) h' h
  rw [← push_append] at hm hu hk
  have hp := hb'.survive q hm hu
  have ha := hb'.at_image hp hz
  have hs : (w++(v++a++r)).length ≤ 2*H := by
    simp only [List.length_append] at hv ⊢
    omega
  rw [← push_append,z.double hb hs hc] at ha
  rw [← push_append] at hk
  have hall := z.double hr hs hc
  rw [hk,Pi.zero_apply] at hall
  split at ha
  · rename_i he
    rw [ite_eq_left he] at hall
    exact hr' hall.symm
  · exact hz ha.symm

theorem double_name (hb : b ∈ null ℚ A Y D) (hr : c ∈ null ℚ A Y D)
    (hb' : Primitive W U s (push ℚ A w b)) (hz : push ℚ A w b y ≠ 0)
    (hr' : Primitive W U s (push ℚ A w c)) (he : push ℚ A w c y ≠ 0) :
    name A a U T (push ℚ A w b) = name A a U T (push ℚ A w c) :=
  name_eq.mpr fun _ hv =>
    ⟨double_transfer u q z hroom hc hr hb hr' he hz hv,
    double_transfer u q z hroom hc hb hr hb' hz he hv⟩

end Cerny.Four
