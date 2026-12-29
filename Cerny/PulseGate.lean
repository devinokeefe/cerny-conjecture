module

public import Cerny.PulseSetup

/-!
# G. Interface for lists used in the sparse pulse contradiction

The density and chart remain those of the same first plateau. It suffices
to produce a suitable almost-full set at arbitrarily large indices. The
power allowed for the list length can depend on both time and cell size.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Filter

universe u

variable {S : Sequence.{u}} (P : CaseASequence S)

def Lists (t s : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in atTop,
    ∃ X ⊆ (S.A i).fullImage (P.q i).B,
      3200 * ((S.A i).fullImage (P.q i).B \ X).card ≤ (S.A i).rank (P.q i).B ∧
      Thick (S.A i) (P.q i).B X (powerBudget (S.n i) t)
        (powerBudget (S.n i) ε) (powerBudget (S.n i) s)

def Amplifies (β : ℝ) : Prop :=
  ∀ z t u ℓ s : ℝ, 0 < z → z < 1 → P.D.p < t → t < u → P.D.q < ℓ → ℓ < 3 →
    u + z < ℓ → 0 < s → s < 1 → s < β + z → Lists P t s

theorem no_lists {h t s : ℝ} (hh : 2 < h) (hp : h < P.D.p)
    (hs : P.α h < s) (hs' : s < 1) (ht : h + 1 - P.α h < t) :
    ¬ Lists P t s := by
  rintro ⟨ε,hε,hf⟩
  apply hf
  filter_upwards [common_setup P hh hp hs hs' ht,
    S.grows.eventually (list_room hε)] with i hq hl
  obtain ⟨⟨u,q⟩, htime, hsize⟩ := hq
  rintro ⟨X,hX,hclose,hthick⟩
  exact q.not_thick hX hclose htime hsize hl hthick

end Cerny.Pulse
