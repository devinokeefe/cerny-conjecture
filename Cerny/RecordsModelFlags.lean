module

public import Cerny.RecordsModelCompare

/-!
# A routed point and the flags for multiple antecedents

Only multiple hits matter when the incoming point was hit already.
The count is bounded separately for each pair of draws.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

open Chart

variable {C α : ℝ}

def multi (Y : Finset (Fin n)) (f : Y → Fin n) (y : Fin n) : Prop :=
  ∃ i j : Y, i ≠ j ∧ f i = y ∧ f j = y

def seen (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (v : List ι)
    (x : Fin n) (f : Y → Fin n) : Prop :=
  ∃ i : Y, A.evalFrom i.val v = x ∧ multi Y f (f i)

theorem flags (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (hl : Y.card - (A.act Y (v++w)).card ≤ d)
    (hw : Y.card - (A.act Y w).card ≤ d) :
    ∑ y ∈ Y, flag (multi Y (obs A Y (v++w)) (A.evalFrom y w)) ≤ 3*d := by
  obtain ⟨I,hi,hu⟩ := remove_bad_origins Y ∅ (fun y => A.evalFrom y (v++w))
  rw [card_empty,add_zero] at hi
  let T := A.act I (v++w)
  have ht : T.card ≤ 2*d := (A.card_act_le ..).trans
    (hi.trans (Nat.mul_le_mul_left 2 hl))
  have hh (z : Fin n) (hz : multi Y (obs A Y (v++w)) z) : z ∈ T := by
    obtain ⟨i,j,hne,h₁,h₂⟩ := hz
    apply A.mem_act.mpr
    refine ⟨i.val,?_,h₁⟩
    by_contra hn
    have he := (hu i.val i.property hn).1 j.val j.property (h₂.trans h₁.symm)
    exact hne (Subtype.ext he.symm)
  apply le_trans (sum_le_sum (s:=Y) (fun y _ => flag_mono (hh (A.evalFrom y w)))) _
  rw [A.sum_flag_hits]
  have hc := A.card_hits_add_card_act_le Y T w []
  rw [List.append_nil,DFA.act_nil] at hc
  exact_mod_cast (show (A.hits Y w T).card ≤ 3*d by omega)

end Cerny.Model

