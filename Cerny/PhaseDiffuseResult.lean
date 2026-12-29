module

public import Cerny.PhaseDiffuseRoute

/-!
# G23. The diffuse-row theorem on one common chart

The positive class exponent and physical prefix horizon are chosen
before the terminal calibration, uniformly over all its possible
outputs. The theorem uses only first-chart data and ordered growth.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse.Setup

open Stat

variable {n k : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {w : List ι} {G : Draw ι} {a h δ : ℝ}
    (s : Setup A w G k a h δ)

include s

theorem checks :
    let x := (n:ℝ)^δ
    Checks n k (powerBudget n h) (defect n δ) (slots x) (depth x) (samples n x)
      (edges n x) (tol x) (peak x) (peak x) ((n:ℝ)^(-12:ℝ)) δ (h + 19*δ) := by
  intro x
  have b := s.box
  have hn := b.npos
  have hd := s.positive
  have hz := defect_le hn δ
  have hpow : (n:ℝ)^(1-δ) = (n:ℝ)/x := by
    rw [Real.rpow_sub hn, Real.rpow_one]
  have hstep : (depth x:ℝ) ≤ (n:ℝ)^(19*δ) := by
    apply b.depth_room.trans_eq
    rw [← Real.rpow_mul_natCast hn.le, Nat.cast_ofNat, mul_comm δ]
  exact ⟨b.large, b.pos, b.slots_k, b.tol_pos, b.peak_pos.le, b.peak_pos, b.peak_one,
    powerBudget_mono b.n_one (by linarith only [hd]),
    Scale.Point.budget_mul hn hstep _,
    powerBudget_mono b.n_one (by linarith only [hd] : 1 - 48*δ ≤ 1-δ),
    b.entropy_time, b.separated, b.wrong, b.edges_pos, b.edge_loss hz,
    (b.tube hz).trans_eq hpow.symm, (b.lost_upper hz).trans_eq hpow.symm, b.slots_low,
    b.ten_tol.trans_eq (Real.rpow_neg hn.le δ).symm⟩

theorem law (hg : (n:ℝ)^(1-δ) < Real.log (A.orderedReturns w (powerBudget n a)).card) :
    Law A (A.fullImage w) G k δ δ (h + 19*δ) := by
  apply s.checks.law s.route le_rfl s.thin s.loss s.add
  rw [Real.rpow_sub s.box.npos, Real.rpow_one] at hg
  exact s.box.inexpensive.trans_lt hg

end Cerny.Diffuse.Setup

namespace Cerny.CaseASequence.LargeReturns

open Filter Stat Diffuse

universe u

variable {S : Sequence.{u}} {P : CaseASequence S} {a : ℝ} (g : P.LargeReturns a)

include g

theorem diffuse_fixed :
    ∃ β b : ℝ, 0 < β ∧ 2 < b ∧ b < P.D.p ∧
      ∀ k : ℕ, 1 ≤ k → ∀ᶠ i in atTop, ∃ G : Draw (S.Letter i),
        Law (S.A i) ((S.A i).fullImage (P.q i).B) G k β β b := by
  obtain ⟨h, hl, hu⟩ := exists_between g.right
  obtain ⟨δ, hd, hb, hs⟩ := P.diffuse_setup g.left hl hu
  refine ⟨δ, h+19*δ, hd, by linarith only [g.left, hl, hd], hb, ?_⟩
  intro k hk
  filter_upwards [hs k hk, g.bound δ hd] with i hi hg
  obtain ⟨G, z⟩ := hi
  exact ⟨G,z.law hg⟩

theorem diffuse :
    ∃ β b : ℝ, 0 < β ∧ 2 < b ∧ b < P.D.p ∧
      ∀ k : ℕ, 0 < k → ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ i in atTop, ∃ G : Draw (S.Letter i),
          Law (S.A i) ((S.A i).fullImage (P.q i).B) G k β δ b := by
  obtain ⟨β,b,hβ,hb,hu,h⟩ := g.diffuse_fixed
  exact ⟨β,b,hβ,hb,hu, fun k hk => ⟨β,hβ,h k hk⟩⟩

end Cerny.CaseASequence.LargeReturns
