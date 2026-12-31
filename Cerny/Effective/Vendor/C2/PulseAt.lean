module

public import Cerny.Main

/-!
# The pulse contradiction at one size (modified copy of PulseSetup and PulseGate)

`Cerny.Pulse.common_setup` and `Cerny.Pulse.no_lists` are stated on a sequence: the loss
exponent `α(h)` is a limit and the bounds hold eventually. Here they hold at one automaton:
the loss `d` at `n^h` is bounded by `n^x ≤ d ≤ n^y` for reals `x, y` given by the caller (at
one size one may take `x = y = log d / log n`), and each `∀ᶠ` input is an explicit size
hypothesis. `ListsAt` and `BaseAt` are `Cerny.Pulse.Lists` and `Cerny.Pulse.Base` at one size.
-/

@[expose] public section

namespace Cerny.Effective.Pulse

open Cerny Cerny.Pulse Real

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {q : Scale.Point ι}
  {ρ p η h s t x y α : ℝ}

/-- `Cerny.Pulse.Lists` at one size, with list exponent `ε`. -/
def ListsAt (A : DFA ι (Fin n)) (B : List ι) (t s ε : ℝ) : Prop :=
  ∃ X ⊆ A.fullImage B, 3200 * (A.fullImage B \ X).card ≤ A.rank B ∧
    Thick A B X (powerBudget n t) (powerBudget n ε) (powerBudget n s)

/-- `Cerny.Pulse.Base` at one size, with power margin `σ`. -/
def BaseAt (A : DFA ι (Fin n)) (B : List ι) (β z t σ : ℝ) : Prop :=
  ∃ X ⊆ A.fullImage B, ((A.fullImage B \ X).card : ℝ) ≤ (n : ℝ) ^ (1 - σ) ∧
    ∀ L : Finset (List ι), L.card ≤ powerBudget n z →
      (∀ v ∈ L, IsReturn B v ∧ v.length ≤ powerBudget n t) →
      ((sites A B X L (powerBudget n β)).card : ℝ) ≤ (n : ℝ) ^ (1 - σ)

/-- `Cerny.Pulse.common_setup` at one size. -/
theorem common_setup_at (hc : A.StronglyConnected) (hn : 1 < (n : ℝ))
    (b : q.Band A ρ p η h) (hlarge : 10 ≤ (n : ℝ) ^ (h - (2 + η)))
    (hα : 0 < α) (hm : α * n ≤ A.rank q.B)
    (hlow : (n : ℝ) ^ x ≤ A.activeLoss q.B (powerBudget n h))
    (hupp : (A.activeLoss q.B (powerBudget n h) : ℝ) ≤ (n : ℝ) ^ y)
    (ht : 0 ≤ t) (hsp : 800 / α ≤ (n : ℝ) ^ (1 - y))
    (htime : 2 ≤ (n : ℝ) ^ (x + t - (1 + h))) (hsize : 8 ≤ (n : ℝ) ^ (s - y)) :
    (∃ u, Setup A q.B u (powerBudget n h) (A.activeLoss q.B (powerBudget n h))) ∧
      A.rank q.B * powerBudget n h ≤
        A.activeLoss q.B (powerBudget n h) * powerBudget n t ∧
      8 * A.activeLoss q.B (powerBudget n h) ≤ powerBudget n s := by
  have hcard := (A.rank_le_card q.B).trans_eq (Fintype.card_fin _)
  exact ⟨setup_of_band hc (by linarith) b hlarge (pulse_sparse hn.le hα hm hupp hsp),
    pulse_room hn.le hcard ht hlow htime, pulse_cells hn.le hupp hsize⟩

/-- `Cerny.Pulse.no_lists` at one size. -/
theorem no_lists_at (hc : A.StronglyConnected) (hn : 1 < (n : ℝ))
    (b : q.Band A ρ p η h) (hlarge : 10 ≤ (n : ℝ) ^ (h - (2 + η)))
    (hα : 0 < α) (hm : α * n ≤ A.rank q.B)
    (hlow : (n : ℝ) ^ x ≤ A.activeLoss q.B (powerBudget n h))
    (hupp : (A.activeLoss q.B (powerBudget n h) : ℝ) ≤ (n : ℝ) ^ y)
    (ht : 0 ≤ t) (hsp : 800 / α ≤ (n : ℝ) ^ (1 - y))
    (htime : 2 ≤ (n : ℝ) ^ (x + t - (1 + h))) (hsize : 8 ≤ (n : ℝ) ^ (s - y))
    {ε : ℝ} (hl : 3200 * log n < powerBudget n ε * log 2) :
    ¬ ListsAt A q.B t s ε := by
  rintro ⟨X, hX, hclose, hthick⟩
  obtain ⟨⟨u, hq⟩, htime', hsize'⟩ :=
    common_setup_at hc hn b hlarge hα hm hlow hupp ht hsp htime hsize
  exact hq.not_thick hX hclose htime' hsize' hl hthick

/-- `Cerny.Pulse.Base.to_lists` at one size. -/
theorem to_lists_at {B : List ι} {g z t μ : ℝ} (h : BaseAt A B g z t μ) (hn : 0 < (n : ℝ))
    (hα : 0 < α) (hm : α * n ≤ A.rank B) (hpow : 3200 / α ≤ (n : ℝ) ^ μ) :
    ListsAt A B t g z := by
  obtain ⟨X, hX, ho, hL⟩ := h
  have hc := (Marker.rpow_pay hn hα hpow).trans hm
  refine ⟨X, hX, ?_, ?_⟩
  · exact_mod_cast (mul_le_mul_of_nonneg_left ho (by norm_num : (0 : ℝ) ≤ 3200)).trans hc
  intro L hl hv
  have h₁ := hL L hl hv
  exact_mod_cast (show (16 : ℝ) * (sites A B X L (powerBudget n g)).card ≤ A.rank B by
    linarith only [hc, h₁, Real.rpow_nonneg (Nat.cast_nonneg n) (1 - μ)])

end Cerny.Effective.Pulse
