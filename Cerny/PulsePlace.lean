module

public import Cerny.PhaseReturnHits
public import Cerny.CorrectionTransport

/-!
# G, marker rank (12). Placing the fresh missing labels

The comparison word is chosen for the current exceptional origins.
This deterministic version needs no independence of consecutive pulses.
-/

@[expose] public section

namespace Cerny.Pulse

open Finset

variable {ι : Type*} {n H d : ℕ} {A : DFA ι (Fin n)}
    {B u : List ι} {Y S I : Finset (Fin n)}

/-- The gain d is available in one command. All quadratic comparisons
through the same chart have individual loss at most d/100. -/
structure Setup (A : DFA ι (Fin n)) (B u : List ι) (H d : ℕ) : Prop where
  connected : A.StronglyConnected
  room : n^2+B.length ≤ 2*H
  short : (u++B).length ≤ 2*H
  loss : A.rank B - (A.act (A.fullImage B) (u++B)).card = d
  positive : 0 < d
  sparse : 800*d ≤ A.rank B
  early : ∀ v : List ι, v.length ≤ n^2 →
    100 * (A.rank B - (A.act (A.fullImage B) (v++B)).card) ≤ d

theorem missing_inter (A : DFA ι (Fin n)) (Y S I : Finset (Fin n)) (v : List ι) :
    ((Y \ A.act S v) ∩ I).card ≤ (Y \ A.act Y v).card + (A.hits (Y \ S) v I).card := by
  have h : (Y \ A.act S v) ∩ I ⊆ (Y \ A.act Y v) ∪ A.act (A.hits (Y \ S) v I) v := by
    intro y hy
    obtain ⟨hys, hi⟩ := mem_inter.mp hy
    obtain ⟨hy', hs⟩ := mem_sdiff.mp hys
    by_cases hx : y ∈ A.act Y v
    · obtain ⟨x, hxin, rfl⟩ := A.mem_act.mp hx
      have hn : x ∉ S := fun h => hs (A.mem_act.mpr ⟨x, h, rfl⟩)
      exact mem_union_right _ (A.mem_act.mpr
        ⟨x, A.mem_hits.mpr ⟨mem_sdiff.mpr ⟨hxin,hn⟩, hi⟩, rfl⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hy',hx⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (A.card_act_le _ _)))

theorem returns (A : DFA ι (Fin n)) (B v : List ι) (Y : Finset (Fin n)) :
    A.act Y (v++B) ⊆ A.fullImage B :=
  (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset v B)

theorem place_hits (hc : A.StronglyConnected) (hY : Y.Nonempty)
    (hd : (Y \ A.act Y u).card = d)
    (hs : d ≤ Y.card) (hI : 10*I.card ≤ Y.card)
    (he : ∀ v : List ι, v.length ≤ n^2 → 100*(Y.card - (A.act Y (v++B)).card) ≤ d) :
    ∃ v : List ι, v.length ≤ n^2 ∧
      100 * (A.hits (Y \ A.act Y u) (v++B) I).card ≤ 22*d := by
  have hcomp := hc.quadratic_comparison
  rw [Fintype.card_fin] at hcomp
  obtain ⟨v, hv, hb⟩ := hcomp.select_fraction Y (Y \ A.act Y u) I hY B
  rw [hd] at hb
  have h := A.card_hits_add_card_act_le Y I (v++B) []
  rw [List.append_nil, DFA.act_nil] at h
  have hg : 100 * (A.hits Y (v++B) I).card ≤ 11 * Y.card := by
    have := he v hv
    omega
  have hh : (100 : ℝ) * (A.hits Y (v++B) I).card ≤ 11 * Y.card := by exact_mod_cast hg
  have hm : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hY)
  refine ⟨v, hv, ?_⟩
  have hm' : (100:ℝ)*(A.hits (Y \ A.act Y u) (v++B) I).card ≤ 22*d := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hb, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)]
  exact_mod_cast hm'

theorem Setup.place (q : Setup A B u H d) (hI : 10*I.card ≤ A.rank B) :
    ∃ v : List ι, v.length ≤ n^2 ∧
      let Z := A.fullImage B \ A.act (A.fullImage B) ((u++B)++(v++B))
      d ≤ Z.card ∧ 100 * Z.card ≤ 101*d ∧ 100 * (Z ∩ I).card ≤ 23*d := by
  let Y := A.fullImage B
  let S := A.act Y (u++B)
  have hs : S ⊆ Y := returns A B u _
  have hd : (Y \ S).card = d := (card_sdiff_of_subset hs).trans q.loss
  have hy : d ≤ Y.card := hd.symm.le.trans (card_le_card sdiff_subset)
  obtain ⟨v, hv, hh⟩ := place_hits q.connected (A.fullImage_nonempty B) hd hy hI q.early
  refine ⟨v, hv, ?_⟩
  rw [DFA.act_append]
  change d ≤ (Y \ A.act S (v++B)).card ∧
    100 * (Y \ A.act S (v++B)).card ≤ 101*d ∧
      100 * ((Y \ A.act S (v++B)) ∩ I).card ≤ 23*d
  have he : 100*(Y.card - (A.act Y (v++B)).card) ≤ d := q.early v hv
  have hi := missing_inter A Y S I (v++B)
  rw [card_sdiff_of_subset (show A.act Y (v++B) ⊆ Y from returns _ _ _ _)] at hi
  have hl := A.loss_subset hs (v++B)
  have hm := A.card_act_le S (v++B)
  have hk := card_le_card hs
  rw [card_sdiff_of_subset hs] at hd
  rw [card_sdiff_of_subset (show A.act S (v++B) ⊆ Y from returns _ _ _ _)]
  change 100 * (A.hits (Y \ S) (v++B) I).card ≤ 22*d at hh
  omega

end Cerny.Pulse
