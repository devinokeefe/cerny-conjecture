module

public import Cerny.PulseList
public import Mathlib.Tactic.Linarith

/-!
# G. A short list of masks with small cells

If every current list left large cells at most sites, each additional
mask could be chosen to save at least (log 2)/3200 per site. The
potential cannot pay for this throughout a logarithmic list.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Finset Real
open scoped Classical

variable {ι : Type*} {n H d T M K : ℕ} {A : DFA ι (Fin n)}
    {B u : List ι} {X : Finset (Fin n)}

theorem Thick.split (h : Thick A B X T M K) (q : Setup A B u H d)
    (hX : X ⊆ A.fullImage B) (hclose : 3200 * (A.fullImage B \ X).card ≤ A.rank B)
    (ht : A.rank B * H ≤ d*T) (hk : 8*d ≤ K)
    {L : Finset (List ι)} (hl : L.card ≤ M)
    (hv : ∀ v ∈ L, IsReturn B v ∧ v.length ≤ T) :
    ∃ v, IsReturn B v ∧ v.length ≤ T ∧
      3200*volume (A.fullImage B) (pattern A X (insert v L)) + A.rank B*log 2 ≤
        3200*volume (A.fullImage B) (pattern A X L) := by
  let Y := A.fullImage B
  let f := pattern A X L
  have hsmall : small Y f (8*d) ⊆ sites A B X L K := by
    intro x hx
    obtain ⟨hy, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy, he.trans_le (hk.trans (Nat.le_succ _))⟩
  obtain ⟨v, hr, hT, he⟩ := q.split f
    ((Nat.mul_le_mul_left 16 (card_le_card hsmall)).trans (h L hl hv)) hX hclose
  refine ⟨v, hr, Nat.le_of_mul_le_mul_left (hT.trans ht) q.positive, ?_⟩
  have hp := volume_drop Y (insert_refines (A := A) (X := X) L v)
  have hgain : (A.rank B:ℝ) ≤ 3200 * cuts (A.fullImage B) (pattern A X L) (A.act X v) := by
    exact_mod_cast he
  unfold Y at hp
  linarith only [hp, mul_le_mul_of_nonneg_right hgain (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem Thick.pay (h : Thick A B X T M K) (q : Setup A B u H d)
    (hX : X ⊆ A.fullImage B) (hclose : 3200 * (A.fullImage B \ X).card ≤ A.rank B)
    (ht : A.rank B * H ≤ d*T) (hk : 8*d ≤ K) (j : ℕ) (hj : j ≤ M) :
    ∃ L : Finset (List ι), L.card ≤ j ∧ (∀ v ∈ L, IsReturn B v ∧ v.length ≤ T) ∧
      3200*volume (A.fullImage B) (pattern A X L) + j*(A.rank B*log 2) ≤
        3200*((A.rank B:ℝ)*log (A.rank B)) := by
  induction j with
  | zero =>
    refine ⟨∅, le_rfl, by simp, ?_⟩
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (volume_upper _ _) (by norm_num)
  | succ j ih =>
    obtain ⟨L,hl,hv,hp⟩ := ih (by omega)
    obtain ⟨v,hr,hv',hg⟩ := h.split q hX hclose ht hk (hl.trans (by omega)) hv
    refine ⟨insert v L, (card_insert_le _ _).trans (by omega), ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact ⟨hr,hv'⟩
      · exact hv w hw
    · rw [Nat.cast_succ]
      linarith only [hp, hg]

theorem Setup.not_thick (q : Setup A B u H d)
    (hX : X ⊆ A.fullImage B) (hclose : 3200 * (A.fullImage B \ X).card ≤ A.rank B)
    (ht : A.rank B * H ≤ d*T) (hk : 8*d ≤ K)
    (hm : 3200*log n < M*log 2) :
    ¬ Thick A B X T M K := by
  intro h
  obtain ⟨L, _, _, hp⟩ := h.pay q hX hclose ht hk M le_rfl
  have hpos : 0 < (A.rank B:ℝ) := Nat.cast_pos.mpr (A.rank_pos B)
  have hn : (A.rank B:ℝ) ≤ n := Nat.cast_le.mpr
    ((A.rank_le_card B).trans_eq (Fintype.card_fin _))
  have hlog : 3200 * log (A.rank B) < M * log 2 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (log_le_log hpos hn) (by norm_num)) hm
  have hv := volume_nonneg (A.fullImage B) (pattern A X L)
  linarith only [hp, hv, mul_lt_mul_of_pos_left hlog hpos]

end Cerny.Pulse
