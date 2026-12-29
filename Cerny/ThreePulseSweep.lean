module

public import Cerny.ThreePulseGain
public import Cerny.ThreePulseStep

/-! # First tree. A complete pulse on singleton outputs -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Pulse Stat Finset
open scoped Classical

universe u

variable {S : Sequence.{u}} {n H d k : ℕ} {ι : Type u}
    {A : DFA ι (Fin n)} {m : Code ι} {X Y Z I : Finset (Fin n)}
    {b v w u q : List ι} {x y : Fin n} {L : Finset (List ι)}

open Diffuse _root_.Cerny.Triple.Tree

variable {κ : Type*} [DecidableEq κ] {D : ℕ}


theorem singleton_step (q : Setup A b u H d) (f : Fin n → κ)
    (hsmall : 64 * (small (A.fullImage b) f (16*d)).card ≤ A.rank b)
    (ht : A.act (A.fullImage b) w ⊆ A.fullImage b)
    (hmiss : 400 * (A.fullImage b \ singles A (A.fullImage b) w).card ≤ 3*A.rank b) :
    ∃ v : List ι, v.length ≤ n^2 ∧
      let Y := A.fullImage b
      let T := ((u++b)++(v++b))++w
      A.act Y T ⊆ Y ∧
      4*cuts Y f (singles A Y w) + d ≤ 4*cuts Y f (singles A Y T) ∧
      (Y \ singles A Y T).card ≤ (Y \ singles A Y w).card + 3*d := by
  let Y := A.fullImage b
  let D := bad Y f (singles A Y w) (2*d)
  obtain ⟨I,hI,hg⟩ := remove_bad_origins Y D (fun x => A.evalFrom x w)
  change I.card ≤ 2 * (Y.card - (A.act Y w).card) + D.card at hI
  have he : 15*I.card ≤ A.rank b := by
    have hD : D.card ≤ (small Y f (16*d)).card + 4*(Y \ singles A Y w).card := by
      rw [show 16*d = 8*(2*d) by omega]
      exact bad_card f _ _ _
    change 64 * (small Y f (16*d)).card ≤ Y.card at hsmall
    change 400 * (Y \ singles A Y w).card ≤ 3*Y.card at hmiss
    have hp : singles A Y w ⊆ A.act Y w := fun _ hx => present_of_one (mem_filter.mp hx).2
    have hh := card_le_card hp
    have he : Y.card-(singles A Y w).card ≤ (Y \ singles A Y w).card := le_card_sdiff _ _
    change 15*I.card ≤ Y.card
    omega
  obtain ⟨v,hv,hl,hu,hc⟩ := place_disturbed q he
  have hi : A.act Y ((u++b)++(v++b)) ⊆ Y := by
    rw [DFA.act_append]
    exact returns A b v _
  refine ⟨v,hv,?_,gain f hi ht hg hl hu hc⟩
  rw [DFA.act_append]
  exact (A.act_mono hi w).trans ht

theorem singleton_sweep (q : Setup A b u H d) (f : Fin n → κ)
    (hsmall : 64 * (small (A.fullImage b) f (16*d)).card ≤ A.rank b)
    (j : ℕ) (hj : 400 * (j*d) ≤ A.rank b) :
    ∃ T : List ι, IsReturn b T ∧ T.length ≤ j*(4*H) ∧
      A.act (A.fullImage b) T ⊆ A.fullImage b ∧
      j*d ≤ 4 * cuts (A.fullImage b) f (singles A (A.fullImage b) T) ∧
      (A.fullImage b \ singles A (A.fullImage b) T).card ≤ 3*(j*d) := by
  induction j with
  | zero =>
    refine ⟨[], Or.inl rfl, ?_⟩
    have h := single_loss (show A.act (A.fullImage b) [] ⊆ A.fullImage b by simp)
    simp at h ⊢
    exact h
  | succ j ih =>
    rw [Nat.succ_mul j d] at hj
    obtain ⟨T, hr, hl, ht, hc, hm⟩ := ih (by omega)
    obtain ⟨v,hv,hret,hgain,hsize⟩ := singleton_step q f hsmall ht (by omega)
    refine ⟨_, hr.prepend u v, ?_, hret, ?_, ?_⟩
    · have hfirst := q.short
      have hroom := q.room
      simp only [List.length_append, Nat.succ_mul j] at hfirst ⊢
      omega
    · rw [Nat.succ_mul j d]
      omega
    · rw [Nat.succ_mul j d]
      omega

theorem singleton_split (q : Setup A b u H d) (f : Fin n → κ)
    (hsmall : 64 * (small (A.fullImage b) f (16*d)).card ≤ A.rank b) :
    ∃ T : List ι, IsReturn b T ∧ d*T.length ≤ A.rank b * H ∧
      A.act (A.fullImage b) T ⊆ A.fullImage b ∧
      A.rank b ≤ 3200 * cuts (A.fullImage b) f (singles A (A.fullImage b) T) := by
  let j := A.rank b / (400*d)
  have hprod : 400*d*j = 400*(j*d) := by ring
  have hd := Nat.mod_lt (A.rank b) (show 0 < 400*d from Nat.mul_pos (by decide) q.positive)
  have hj := Nat.mod_add_div (A.rank b) (400*d)
  change _ + (400*d)*j = A.rank b at hj
  rw [hprod] at hj
  have he : 400 * (j*d) ≤ A.rank b := by omega
  have hl : A.rank b < 400*(j*d)+400*d := by omega
  obtain ⟨T, hr, ht, hh, hg, _⟩ := singleton_sweep q f hsmall j he
  refine ⟨T, hr, ?_, hh, ?_⟩
  · calc
      _ ≤ d * (j * (4*H)) := Nat.mul_le_mul_left _ ht
      _ = (4 * (j*d)) * H := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have hs := q.sparse
    omega

end Cerny.Triple
