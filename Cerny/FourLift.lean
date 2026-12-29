module

public import Cerny.RecordsFourInput
public import Cerny.KernelSpace

/-! # Ratio four (28). Saturated tests and regular lifts -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan Diffuse
open scoped Classical

universe u

variable {n H M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z R T T' : Finset (Fin n)} {w v g t a D : List ι}
    {x y z q q' : Fin n} {U V : Draw ι} {c : ℝ}
    {b : Fin n → ℝ}

def Cancels (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D : List ι) (H : ℕ) :=
  ∀ b ∈ Kernel.space A Y D, ∀ g : List ι, g.length ≤ 2*H →
    ∀ y, 3 ≤ (cell A Y g y).card → ∑ x ∈ cell A Y g y, b x = 0

def Saturated (A : DFA ι (Fin n)) (X Y : Finset (Fin n)) (U : Draw ι) (D : List ι)
    (T : Finset (Fin n)) : Prop :=
  T ⊆ Y ∧ T.card = 4 ∧ ∃ w z, T = cell A X (w++D) z ∧
    9/10 ≤ U.law.prob (fun j => (cell A X (U.word j ++ (w++D)) z).card ≤ 4)

def GoodLift (A : DFA ι (Fin n)) (X : Finset (Fin n)) (D w : List ι)
    (q : Fin n) : Prop :=
  ∃ x ∈ X, A.evalFrom x w = q ∧ x ∉ Kernel.wide A X D 1 ∧
    UniqueOrigin X (fun z => A.evalFrom z w) x

theorem goodLift_of_cap
    (hh : T ⊆ A.act X v)
    (hsize : T.card = 4) (ht : T = cell A X w z)
    (hu : (cell A X (v++w) z).card ≤ 4) (hq : q ∈ T)
    (hr : ∀ x ∈ Kernel.wide A X D 1, A.evalFrom x v ≠ q) :
    GoodLift A X D v q := by
  let C := cell A X (v++w) z
  have hpre (x) (hx : x ∈ X) (he : A.evalFrom x v ∈ T) : x ∈ C := by
    rw [ht] at he
    exact mem_filter.mpr ⟨hx,by rw [DFA.evalFrom_of_append]; exact (mem_filter.mp he).2⟩
  have hs : T ⊆ A.act C v := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := A.mem_act.mp (hh hy)
    exact A.mem_act.mpr ⟨x,hpre x hx hy,rfl⟩
  have hi := (A.card_act_eq_iff C v).mp (le_antisymm (A.card_act_le C v)
    (hu.trans (hsize.symm.le.trans (card_le_card hs))))
  obtain ⟨x,hx,he⟩ := A.mem_act.mp (hh hq)
  refine ⟨x,hx,he,fun h => hr x h he,?_⟩
  intro y hy he'
  change A.evalFrom y v = A.evalFrom x v at he'
  exact hi (hpre y hy ((he'.trans he).symm ▸ hq)) (hpre x hx (he.symm ▸ hq)) he'

theorem Saturated.zero (ht : Saturated A X Y U D T) (hb : b ∈ Kernel.space A X D) :
    ∑ x ∈ T, b x = 0 := by
  obtain ⟨w,z,he,_⟩ := ht.2.2
  rw [he,cell,sum_filter]
  have hz := congrFun (hb.1 w) z
  rw [DFA.pushRow_apply] at hz
  refine Eq.trans ?_ hz
  apply sum_subset (subset_univ _)
  intro x _ hx
  rw [Kernel.zero hb hx,ite_self]

end Cerny.Four
