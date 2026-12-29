module

public import Cerny.RecordsFullResult
public import Cerny.PhaseStatFamily

/-!
# S2. A family at a fixed observation exponent

The one-point mixer, the early chart word, and the two concrete loss
cutoffs are preserved when passing to the tail. The additional bounds
on length and horizon are invariant under further subsequences.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny

universe u

variable {S : Sequence.{u}} {α δ x h : ℝ}

namespace Stat.Family

structure Physical (F : Family S α δ x) (h : ℝ) : Prop where
  power : 2 < h
  duration : ∀ i, (F.chart i).H = powerBudget (S.n i) h
  short : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, (F.chart i).b ≤ powerBudget (S.n i) (2 + η)

theorem Physical.subseq {F : Family S α δ x} (z : Physical F h)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Physical (F.subseq φ hφ) h :=
  ⟨z.power, fun i => z.duration (φ i),
    fun η hη => hφ.tendsto_atTop.eventually (z.short η hη)⟩

end Stat.Family

namespace Scale.Routed

open Cerny.Stat

variable {D : S.ProfileDrop} {q : (i : ℕ) → Point (S.Letter i)} {ρ : ℝ}
    (c : Routed D q ρ)

include c

theorem family (hα : α < D.x) (hd : 0 < δ) (hl : 2 + 2 * δ ≤ h)
    (hu : h + 2 * δ ≤ D.p) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (F : Family (S.subseq φ hφ) α δ D.x),
      F.Physical h ∧ ∀ i, (F.chart i).B = (q (φ i)).B ∧
        (F.chart i).b = 2 * (q (φ i)).T ∧
        (F.chart i).d = (S.A (φ i)).activeLoss (q (φ i)).B (2 * powerBudget (S.n (φ i)) h) ∧
        (F.chart i).d₀ = (S.A (φ i)).activeLoss (q (φ i)).B (q (φ i)).T := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (c.full_input hα hd)
  let φ := fun i => N + i
  have hφ : StrictMono φ := fun _ _ hij => Nat.add_lt_add_left hij _
  let S' := S.subseq φ hφ
  have hw (i : ℕ) :
      ∃ w : Window (S'.A i) α δ, w.H = powerBudget (S'.n i) h ∧
        w.B = (q (φ i)).B ∧ w.b = 2 * (q (φ i)).T ∧
        w.d = (S.A (φ i)).activeLoss (q (φ i)).B (2 * powerBudget (S.n (φ i)) h) ∧
        w.d₀ = (S.A (φ i)).activeLoss (q (φ i)).B (q (φ i)).T := by
    obtain ⟨Ω, hΩ, p, W, hz⟩ := hN (φ i) (Nat.le_add_right N i)
    exact ⟨⟨_, _, _, _, _, Ω, hΩ, p, W, hz h hl hu⟩, rfl, rfl, rfl, rfl, rfl⟩
  choose w hw using hw
  have ht : S'.Subcubic (fun i => (w i).b) := by
    have h₃ : h < 3 := by
      linarith only [hu, hd, D.ordered, D.right_lt]
    apply squeeze_zero (fun _ => by positivity) _ (S'.subcubic_power h₃)
    intro i
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((w i).f.room.trans_eq (hw i).1)) (by positivity)
  have hr : Tendsto (fun i => ((S'.A i).rank (w i).B : ℝ) / S'.n i) atTop (𝓝 D.x) := by
    apply (c.toCommon.chart_density.comp hφ.tendsto_atTop).congr'
    filter_upwards with i
    rw [(hw i).2.1]
    rfl
  let F : Family S' α δ D.x :=
    ⟨w, ht, hr, D.record.subseq hφ, D.pos.trans D.drop, hd⟩
  refine ⟨φ, hφ, F, ⟨by linarith only [hl, hd], fun i => (hw i).1, ?_⟩, fun i => (hw i).2⟩
  intro η hη
  filter_upwards [hφ.tendsto_atTop.eventually (c.cost hη)] with i hi
  exact (hw i).2.2.1.trans_le hi

end Scale.Routed

end Cerny
