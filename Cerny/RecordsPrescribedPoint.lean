module

public import Cerny.CorrectionScalePoint
public import Cerny.PhaseReturn

/-!
# S1. Prescribed loss at one physical point

All the words use the single chart B. The early horizon q.H controls
each advance, while K controls arbitrary later tests on the chart.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {q : Point ι} {ρ : ℝ} {H K L : ℕ}

/-- A common short-loss bound and prescribed intermediate ranks. -/
structure Prescribed (A : DFA ι (Fin n)) (B : List ι) (H L : ℕ) (R : ℝ) : Prop where
  stable : ∀ v : List ι, v.length ≤ 10 * H →
    A.rank B - (A.act (A.fullImage B) v).card ≤ L
  returns : ∀ D : ℕ, L ≤ D → 10 * D ≤ A.rank B →
    ∃ w : List ι, (w.length : ℝ) ≤ D * R ∧ A.act (A.fullImage B) w ⊆ A.fullImage B ∧
      D ≤ A.rank B - (A.act (A.fullImage B) w).card ∧
      A.rank B - (A.act (A.fullImage B) w).card ≤ D + L ∧
      ∀ v : List ι, v.length ≤ 10 * H →
        (A.act (A.fullImage B) w).card - (A.act (A.act (A.fullImage B) w) v).card ≤ L

namespace Point.Good

variable (g : q.Good A ρ)

include g

theorem exact_gap {t : ℕ} (ht : q.T ≤ t) :
    ((A.rank q.B - A.minRank t : ℕ) : ℝ) = A.rankR q.T - A.rankR t := by
  rw [Nat.cast_sub (A.minRank_le (g.select.short.trans ht)), g.select.optimal]
  rfl

theorem prescribed (hc : A.StronglyConnected) (hn : 0 < (n : ℝ))
    (hl : q.H ≤ H) (hh : 11 * H ≤ K)
    (hs : 64 * (A.rankR (q.s 0) - A.rankR K) ≤ A.rankR K / 2)
    (hu : 1 + 10 * (n : ℝ) * ((11 * H : ℕ) : ℝ) / K ≤ L)
    (hc' : 12 * (q.H : ℝ) ≤ (n : ℝ) ^ ρ * (n : ℝ) ^ (2 - ρ / 2)) :
    Prescribed A q.B H L ((n : ℝ) ^ (2 - ρ / 2)) := by
  let d := A.rank q.B - A.minRank q.H
  have hq := g.short
  have hbig : A.rank q.B - A.minRank (11 * H) ≤ L := by
    have ht : q.T ≤ 11 * H := by omega
    have hb := g.select.uniform K (by omega) hs (11 * H) ht hh
    rw [← g.exact_gap ht] at hb
    exact Nat.cast_le.mp (hb.trans hu)
  have hstable (v : List ι) (hv : v.length ≤ 10 * H) :
      A.rank q.B - (A.act (A.fullImage q.B) v).card ≤ L := by
    have hlen := g.select.short
    have hv' : (q.B ++ v).length ≤ 11 * H := by rw [List.length_append]; omega
    have hm := A.minRank_le hv'
    rw [DFA.rank, DFA.fullImage_append] at hm
    exact (Nat.sub_le_sub_left hm _).trans hbig
  refine ⟨hstable, ?_⟩
  intro D hdD hD
  have hpow : (n : ℝ) ^ ρ ≤ d := g.gain.trans_eq (g.exact_gap hq).symm
  have hpos : 0 < d := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn _).trans_le hpow)
  have hd : d ≤ D :=
    ((Nat.sub_le_sub_left (A.minRank_antitone (show q.H ≤ 11 * H by omega)) _).trans hbig).trans hdD
  have hearly : 10 * (A.rank q.B - A.minRank (3 * q.T)) ≤ d := by
    have h := g.early
    rw [← g.exact_gap (show q.T ≤ 3 * q.T by omega), ← g.exact_gap hq] at h
    exact_mod_cast h
  obtain ⟨w, hw, hret, hlo, hhi, _⟩ := A.prescribed_return hc g.quadratic hq
    g.select.short hpos le_rfl hearly (fun v hv => hstable v (by omega)) hd hD
  refine ⟨w, ?_, hret, hlo, hhi, fun v hv => (A.loss_subset hret v).trans (hstable v hv)⟩
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hn ρ)
  have hlen : (d : ℝ) * w.length ≤ 12 * (D : ℝ) * q.H := by exact_mod_cast hw
  linarith only [hlen, mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg w.length),
    mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg D)]

end Point.Good

end Cerny.Scale
