module

public import Cerny.RecordsStopRecovery
public import Cerny.PhaseDiffuseInput
public import Cerny.MarkerMetric

/-!
# Common selector. Coordinate evaluations on a specified chart

All physical points are indexed by the original states. The kernel
condition is global, with an explicit restriction of support to the
chosen chart. Transport from another chart is a separate operation.
-/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

def space (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D : List ι) : Set (Fin n → ℝ) :=
  {r | Null A D r ∧ rowSupport r ⊆ Y}

def eval (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D : List ι)
    (x : Fin n) (r : ↥(space A Y D)) : ℝ := r.val x

theorem eval_eq :
    eval A Y D x = eval A Y D y ↔ ∀ r ∈ space A Y D, r x = r y := by
  constructor
  · intro h r hr
    exact congrFun h ⟨r,hr⟩
  intro h
  exact funext fun r => h r.val r.property

def wide (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D : List ι) (M : ℕ) :=
  Y.filter fun i => M < (Y.filter fun j => ∀ r ∈ space A Y D, r i = r j).card

theorem mem_wide : x ∈ wide A Y D M ↔
    x ∈ Y ∧ M < (Y.filter fun y => ∀ r ∈ space A Y D, r x = r y).card :=
  mem_filter

theorem class_eq :
    (Y.filter fun y => ∀ r ∈ space A Y D, r x = r y) =
      (Y.filter fun y => eval A Y D y = eval A Y D x) := by
  apply filter_congr
  intro y _
  rw [eq_comm,eval_eq]

theorem wide_eq : wide A Y D M = Y \ Marker.small Y (eval A Y D) M := by
  ext x
  simp only [mem_wide, class_eq, mem_sdiff, Marker.small, mem_filter, not_and, not_le]
  tauto

theorem zero (hr : r ∈ space A Y D) (hx : x ∉ Y) : r x = 0 :=
  Classical.byContradiction fun h => hx (hr.2 (mem_rowSupport.mpr h))

theorem transport (hr : r ∈ space A X D) (hi : A.act X w ⊆ Y) :
    A.pushRow w r ∈ space A Y D :=
  ⟨Null.stable A D r hr.1 w, (pushRow_support (A := A) w hr.2).trans hi⟩

theorem consistent (hr : r ∈ space A Y D) (hi : A.act Y a ⊆ Y)
    (hw : T = Diffuse.cell A Y (w ++ D) z) :
    ∑ x ∈ T, A.pushRow a r x = 0 := by
  have h := transport hr hi
  have hz := congrFun (h.1 w) z
  rw [hw, Diffuse.cell, sum_filter]
  rw [DFA.pushRow_apply] at hz
  refine Eq.trans ?_ hz
  apply sum_subset (subset_univ _)
  intro x _ hx
  rw [zero h hx, ite_self]

theorem previous (hi : A.act X w ⊆ Y)
    (hx : UniqueOrigin X (fun z => A.evalFrom z w) x)
    (hy : UniqueOrigin X (fun z => A.evalFrom z w) y)
    (he : eval A Y D (A.evalFrom x w) = eval A Y D (A.evalFrom y w)) :
    eval A X D x = eval A X D y := by
  apply eval_eq.mpr
  intro r hr
  have h := eval_eq.mp he _ (transport hr hi)
  rwa [pushRow_at_unique hr.2 hx, pushRow_at_unique hr.2 hy] at h

end Cerny.Kernel
