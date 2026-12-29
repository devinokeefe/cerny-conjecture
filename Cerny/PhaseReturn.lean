module

public import Cerny.PhaseReturnRepeat

/-!
# S1. Prescribing a rank loss on a full chart
-/

@[expose] public section

namespace DFA

variable {α : Type*} {n T H d L D : ℕ} {B : List α} (A : DFA α (Fin n))

/-- S1.6. Transfer a physical minimum-rank word to every subset still
holding at least nine tenths of the chart. -/
theorem chart_advance (hc : A.StronglyConnected) (hn : n ^ 2 ≤ T) (ht : T ≤ H)
    (hb : B.length ≤ T) (hd : d ≤ A.rank B - A.minRank H)
    (hsmall : 10 * (A.rank B - A.minRank (3 * T)) ≤ d)
    (Z : Finset (Fin n)) (hz : 10 * (A.fullImage B \ Z).card ≤ A.rank B) :
    ∃ v : List α, v.length ≤ 4 * H ∧ A.act Z v ⊆ A.fullImage B ∧
      d ≤ 2 * (Z.card - (A.act Z v).card) := by
  obtain ⟨u, hu, he⟩ := A.exists_minRank H
  have hq : A.WordComparison (n ^ 2) (1 / 2) := by
    simpa only [Fintype.card_fin] using hc.quadratic_comparison
  have hret (v : List α) (_ : v.length ≤ n ^ 2) :
      A.act (A.fullImage B) (v ++ B) ⊆ A.fullImage B := by
    rw [act_append]
    exact A.act_subset_fullImage _ _
  have hstart (v : List α) (hv : v.length ≤ n ^ 2) :
      10 * (A.rank B - (A.act (A.fullImage B) (v ++ B)).card) ≤ d := by
    have hu' : (B ++ (v ++ B)).length ≤ 3 * T := by
      rw [List.length_append, List.length_append]
      omega
    have hmin := A.minRank_le hu'
    rw [rank, fullImage_append] at hmin
    omega
  have hg : d ≤ A.rank B - (A.act (A.fullImage B) (u ++ B)).card := by
    rw [act_append]
    have hr : (A.act (A.fullImage B) u).card ≤ A.minRank H :=
      (Finset.card_le_card (A.act_subset_fullImage _ _)).trans_eq he
    have := A.card_act_le (A.act (A.fullImage B) u) B
    omega
  obtain ⟨v, hv, hcost⟩ := hq.transfer_loss (A.fullImage_nonempty B) hz hret hstart hg
  refine ⟨(v ++ B) ++ (u ++ B), ?_, ?_, hcost⟩
  · simp only [List.length_append]
    omega
  · rw [act_append, act_append _ _ u B]
    exact A.act_subset_fullImage _ _

/-- S1.7. Crossing any prescribed rank loss with controlled overshoot
and a common bound on every subsequent short loss. -/
theorem prescribed_return (hc : A.StronglyConnected) (hn : n ^ 2 ≤ T) (ht : T ≤ H)
    (hb : B.length ≤ T) (hpos : 0 < d) (hd : d ≤ A.rank B - A.minRank H)
    (hsmall : 10 * (A.rank B - A.minRank (3 * T)) ≤ d)
    (hlarge : ∀ v : List α, v.length ≤ 10 * H →
      A.rank B - (A.act (A.fullImage B) v).card ≤ L)
    (hdD : d ≤ D) (hD : 10 * D ≤ A.rank B) :
    ∃ h : List α, d * h.length ≤ 12 * D * H ∧ A.act (A.fullImage B) h ⊆ A.fullImage B ∧
      D ≤ A.rank B - (A.act (A.fullImage B) h).card ∧
      A.rank B - (A.act (A.fullImage B) h).card ≤ D + L ∧
      ∀ v : List α, v.length ≤ 10 * H →
        (A.act (A.fullImage B) h).card - (A.act (A.act (A.fullImage B) h) v).card ≤ L := by
  have hadv (Z : Finset (Fin n)) (hz : Z ⊆ A.fullImage B)
      (hmiss : 10 * (A.fullImage B \ Z).card ≤ A.rank B) :
      ∃ v : List α, v.length ≤ 4 * H ∧ A.act Z v ⊆ A.fullImage B ∧
        d ≤ 2 * (Z.card - (A.act Z v).card) ∧ Z.card - (A.act Z v).card ≤ L := by
    obtain ⟨v, hv, hsub, ha⟩ := A.chart_advance hc hn ht hb hd hsmall Z hmiss
    exact ⟨v, hv, hsub, ha, (A.loss_subset hz v).trans (hlarge v (by omega))⟩
  obtain ⟨h, hh, hsub, hlo, hhi⟩ := A.first_crossing (Y := A.fullImage B) hpos hdD hD hadv
  rw [show 3 * D * (4 * H) = 12 * D * H by ring] at hh
  exact ⟨h, hh, hsub, hlo, hhi, fun v hv => (A.loss_subset hsub v).trans (hlarge v hv)⟩

end DFA
