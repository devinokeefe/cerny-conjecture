module

public import Cerny.SelectorLetters
public import Cerny.SelectorTupleBounds

/-!
# Case B, Part 3.4. Instantiating the routed tuple parameters

Only the uncompressed short selector b is used for the fan. Its
longer extension serves separately for the menus in Part 4.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales.Sizes

open Lists

variable {α : Type*} {n : ℕ} {A : DFA α (Fin n)} {β θ r R : ℝ}
    {d c w : List α} (h : Sizes n r R)

include h

theorem tuple_routes (hR : R = (n : ℝ) ^ (θ / 8)) (S : A.PrivateSelector β θ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hd : A.CompressionWord (A.fullImage w) θ 180 c)
    (hprot : A.Protected (A.fullImage w) (horizon n R)) :
    Tuple.Routes A (A.fullImage w) S.b S.p c (path n R) (2 * letters n R 1440) (fan R) := by
  have hl : c.length ≤ path n R := by
    apply le_trans _ (h.within_path (by decide : 33 ≤ 1440))
    rw [floor_normalize h.npos hR (by norm_num : ((1440 : ℕ) : ℝ) / 8 = 180)]
    exact hd.len
  have ht : 2 * path n R ≤ horizon n R := by unfold path; omega
  have hs' := h.route_schedule
  refine ⟨hc, hs, A.fullImage_nonempty w, hprot.mono (by omega), S.privateB.mono ?_,
    ?_, ?_⟩
  · exact ht.trans_eq (horizon_eq h.npos hR)
  · rw [Fintype.card_fin]
    exact h.route_stage hR S hd
  · rw [Nat.succ_mul] at hs'
    omega

theorem tuple_budget (hR : R = (n : ℝ) ^ (θ / 8)) (hn : (n : ℝ) ≤ r * A.rank w)
    (S : A.PrivateSelector β θ) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hd : A.CompressionWord (A.fullImage w) θ 32 d)
    (hd' : A.CompressionWord (A.fullImage w) θ 180 c)
    (hprot : A.Protected (A.fullImage w) (horizon n R)) :
    ∃ U : Budget A (A.fullImage w) d (reserve n R) (marks R),
      U.c = c ∧ U.J = path n R ∧ U.M = lists R ∧ U.N = cap R ∧ U.B = secondCap R := by
  have hl : d.length ≤ path n R := by
    apply le_trans _ (h.within_path (by decide : 33 ≤ 256))
    rw [floor_normalize h.npos hR (by norm_num : ((256 : ℕ) : ℝ) / 8 = 32)]
    exact hd.len
  have hsafe : d.length + 3 * path n R ≤ reserve n R := by
    unfold path reserve at *
    omega
  have hr := h.Rpos
  have hp : 1 ≤ marks R := Nat.le_floor (by simpa using h.R1)
  have hk : 0 < stages R := Nat.ceil_pos.mpr (by positivity)
  have hm : 0 < lists R := Nat.ceil_pos.mpr (by positivity)
  have hroutes := h.tuple_routes hR S hc hs hd' hprot
  refine ⟨⟨S.b, S.p, c, path n R, 2 * letters n R 1440, fan R, stages R, pairs R,
    secondCap R, lists R, cap R, hroutes, hp, hk, hm, hsafe, ?_, h.route_schedule, ?_,
    h.tuple_load⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rw [Fintype.card_fin]
    exact h.tuple_space
  · rw [Fintype.card_fin]
    exact h.tuple_score (A.rank_pos w) hn

end Cerny.Phase.Scales.Sizes
