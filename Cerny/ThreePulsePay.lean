module

public import Cerny.ThreePulseCode
public import Cerny.ThreePulseProbe

/-! # First tree. A logarithmic list of singleton probes -/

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


open Real

variable {T M K : ℕ}

theorem marked_split (q : Setup A b u H d)
    (hm : ∀ w ∈ m.words, A.act (A.fullImage b) w ⊆ A.fullImage b ∧
      A.rank b - (A.act (A.fullImage b) w).card ≤ D)
    (hc : 6400*(m.words.card*(2*D)) ≤ A.rank b)
    (h : ∀ L : Finset (List ι), L.card ≤ M →
      (∀ v ∈ L, IsReturn b v ∧ v.length ≤ T) →
      64*(A.fullImage b \ m.large A (A.fullImage b) L K).card ≤ A.rank b)
    (ht : A.rank b * H ≤ d*T) (hk : 16*d ≤ K)
    {L : Finset (List ι)} (hl : L.card ≤ M)
    (hv : ∀ v ∈ L, IsReturn b v ∧ v.length ≤ T) :
    ∃ v, IsReturn b v ∧ v.length ≤ T ∧
      6400*volume (A.fullImage b) (m.colour A (A.fullImage b) (insert v L)) + A.rank b*log 2 ≤
        6400*volume (A.fullImage b) (m.colour A (A.fullImage b) L) := by
  let Y := A.fullImage b
  let f := m.colour A (A.fullImage b) L
  have hsmall := m.small_subset A Y L hk
  obtain ⟨v, hr, hT, hret, he⟩ := singleton_split q f
    ((Nat.mul_le_mul_left 64 (card_le_card hsmall)).trans (h L hl hv))
  refine ⟨v, hr, Nat.le_of_mul_le_mul_left (hT.trans ht) q.positive, ?_⟩
  have hp := volume_drop Y (m.marked_refines A Y L v)
  have hf := Code.marked_cuts (D:=D) f hm hret
  have hi : A.rank b ≤ 6400*cuts Y f (m.marked A Y v) := by
    unfold Y
    omega
  have hgain : (A.rank b:ℝ) ≤ 6400 * cuts Y f (m.marked A Y v) := by
    exact_mod_cast hi
  unfold f at hgain
  linarith only [hp, mul_le_mul_of_nonneg_right hgain (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem marked_pay (q : Setup A b u H d)
    (hm : ∀ w ∈ m.words, A.act (A.fullImage b) w ⊆ A.fullImage b ∧
      A.rank b - (A.act (A.fullImage b) w).card ≤ D)
    (hc : 6400*(m.words.card*(2*D)) ≤ A.rank b)
    (h : ∀ L : Finset (List ι), L.card ≤ M →
      (∀ v ∈ L, IsReturn b v ∧ v.length ≤ T) →
      64*(A.fullImage b \ m.large A (A.fullImage b) L K).card ≤ A.rank b)
    (ht : A.rank b * H ≤ d*T) (hk : 16*d ≤ K) (j : ℕ) (hj : j ≤ M) :
    ∃ L : Finset (List ι), L.card ≤ j ∧ (∀ v ∈ L, IsReturn b v ∧ v.length ≤ T) ∧
      6400*volume (A.fullImage b) (m.colour A (A.fullImage b) L) + j*(A.rank b*log 2) ≤
        6400*((A.rank b:ℝ)*log (A.rank b)) := by
  induction j with
  | zero =>
    refine ⟨∅, le_rfl, by simp, ?_⟩
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (volume_upper _ _) (by norm_num)
  | succ j ih =>
    obtain ⟨L,hl,hv,hp⟩ := ih (by omega)
    obtain ⟨v,hr,hv',hg⟩ := marked_split q hm hc h ht hk (hl.trans (by omega)) hv
    refine ⟨insert v L, (card_insert_le _ _).trans (by omega), ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact ⟨hr,hv'⟩
      · exact hv w hw
    · rw [Nat.cast_succ]
      linarith only [hp, hg]

theorem probe : Probe.{u} := by
  intro ι n H d T M K D A b u m q hm hc ht hk he h
  obtain ⟨L, _, _, hp⟩ := marked_pay q hm hc h ht hk M le_rfl
  have hpos : 0 < (A.rank b:ℝ) := Nat.cast_pos.mpr (A.rank_pos b)
  have hn : (A.rank b:ℝ) ≤ n := Nat.cast_le.mpr
    ((A.rank_le_card b).trans_eq (Fintype.card_fin _))
  have hlog : 6400 * log (A.rank b) < M * log 2 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (log_le_log hpos hn) (by norm_num)) he
  have hv := volume_nonneg (A.fullImage b) (m.colour A (A.fullImage b) L)
  linarith only [hp, hv, mul_lt_mul_of_pos_left hlog hpos]

end Cerny.Triple
