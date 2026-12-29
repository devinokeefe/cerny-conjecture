module

public import Cerny.RecordsStopCheap

/-!
# The pre-two chart. The last open interval below two

The multiplier j may exceed one. No equality of the limiting
densities immediately below and immediately above two is required.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}


open Filter
open scoped Topology

variable {S : Sequence.{u}} {P : S.RankProfile} {p t x : ℝ}

theorem Cheap.plateau (c : Cheap S p) (D : S.ProfileDrop) :
    ∃ (q x : ℝ) (j : ℕ), p < q ∧ q < 2 ∧ 0 < x ∧ 1 ≤ j ∧ x = j*D.x ∧
      D.profile.ConstantOn q 2 x := by
  classical
  let L (j : ℕ) := 1 ≤ j ∧ ∃ t : ℝ, p < t ∧ t < 2 ∧
    D.profile.Regular t (j*D.x)
  have hL : ∃ j, L j := by
    obtain ⟨t,ht,ht',hr⟩ := D.profile.exists_regular_between c.upper
    obtain ⟨k,hk,he⟩ := c.ratio D hr ht.le ht'
    exact ⟨k,hk,t,ht,ht',he ▸ hr⟩
  let j := Nat.find hL
  have h : L j := Nat.find_spec hL
  obtain ⟨hj,q,hq,hq',hr⟩ := h
  have hx := D.pos.trans D.drop
  refine ⟨q,j*D.x,j,hq,hq',by positivity,hj,rfl,?_⟩
  intro a ha ha'
  refine le_antisymm (hr.power_le ha) ?_
  obtain ⟨t,ht,ht',hu⟩ := D.profile.exists_regular_between ha'
  have ht'' := (hq.trans ha).trans ht
  obtain ⟨k,hk,he⟩ := c.ratio D hu ht''.le ht'
  have hjk : j ≤ k := Nat.find_min' hL
    (show L k from ⟨hk,t,ht'',ht',he ▸ hu⟩)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hx.le).trans
    (he.symm.trans_le (hu.le_power ht))

end Cerny.Rowan
