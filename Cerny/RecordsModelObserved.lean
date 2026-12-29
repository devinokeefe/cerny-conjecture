module

public import Cerny.RecordsModelFlags

/-! # Transporting a good tuple through an observed map -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y Z : Finset (Fin n)} {v w : List ι} {W : Submodule ℚ (Fin n → ℚ)}

/-- A test determined just by the ordered array F. -/
def Observed (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (W : Submodule ℚ (Fin n → ℚ)) (Z : Finset (Fin n))
    (v : List ι) (F : ↥Y → Fin n) : Prop :=
  ∃ u, obs A Y u = F ∧ ∀ b ∈ W, ∑ x ∈ Z, push ℚ A u b (A.evalFrom x v) = 0

theorem observed_iff (hw : carrier W ⊆ Y) :
    Observed A Y W Z v (obs A Y w) ↔
      ∀ b ∈ W, ∑ x ∈ Z, push ℚ A w b (A.evalFrom x v) = 0 := by
  constructor
  · rintro ⟨u,he,h⟩ b hb
    have hpush : push ℚ A u b = push ℚ A w b := by
      funext x
      rw [push_apply,push_apply]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ Y
      · have he' : A.evalFrom i u = A.evalFrom i w := congrFun he ⟨i,hi⟩
        rw [he']
      · rw [supp_sub.mp (carrier_sub.mp hw b hb) i hi,ite_self,ite_self]
    rw [← hpush]
    exact h b hb
  · exact fun h => ⟨w,rfl,h⟩

private theorem unique_at_unseen {x : Fin n} (hx : x ∈ A.act Y w)
    (hu : ¬ seen A Y w x (obs A Y (w++v))) :
    UniqueOrigin (A.act Y w) (fun y => A.evalFrom y v) x := by
  obtain ⟨i,hi,hix⟩ := A.mem_act.mp hx
  intro y hy he
  obtain ⟨j,hj,hjy⟩ := A.mem_act.mp hy
  by_contra hn
  apply hu
  refine ⟨⟨i,hi⟩,hix,⟨i,hi⟩,⟨j,hj⟩,?_,rfl,?_⟩
  · intro hij
    have heq : i = j := congrArg Subtype.val hij
    exact hn (hjy.symm.trans (heq ▸ hix))
  · change A.evalFrom j (w++v) = A.evalFrom i (w++v)
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,hjy,hix]
    exact he

theorem observed_of_good (hw : carrier W ⊆ Y) (hg : Good A Y W w Z)
    (hu : ∀ x ∈ Z, ¬ seen A Y w x (obs A Y (w++v))) :
    Observed A Y W Z v (obs A Y (w++v)) := by
  apply (observed_iff hw).mpr
  intro b hb
  apply Eq.trans _ (hg.2 b hb)
  apply sum_congr rfl
  intro x hx
  rw [push_append]
  exact push_unique (supp_push (carrier_sub.mp hw b hb) w)
    (unique_at_unseen (hg.1 hx) (hu x hx))

end Cerny.Model

