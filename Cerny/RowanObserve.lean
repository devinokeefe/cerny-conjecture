module

public import Cerny.RowanIterate
public import Cerny.RowanDisplay
public import Cerny.PhaseRowanMark
public import Cerny.PhaseRowanCoding

/-!
# Rowan (1)–(8). A trial from the physical mixer and terminal readout
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Stat Finset Real

universe u

variable {n C L k K : ℕ} {ι : Type u} [Finite ι] {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {p : Fin n → ℝ} {G F : Draw ι}
    {w : List ι} {α b price σ R c D ρ W r : ℝ}

/-- The zero-th level is fixed by the accuracy required in rounding. -/
def tolerance (k : ℕ) := 1 / (100 * (k:ℝ))

theorem tolerance_pos (hk : 1 ≤ k) : 0 < tolerance k := by
  have hk' : 0 < k := hk
  unfold tolerance
  positivity

theorem tolerance_bound (hk : 1 ≤ k) {v : ℝ} (hv : v ≤ tolerance k) :
    100 * (k : ℝ) * v ≤ 1 := by
  have hk' : 0 < k := hk
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hv

omit [Finite ι] in
/-- The prefix of the reverse process preserves membership in Y.
This is the only restriction on words in the early stopping test. -/
theorem Readout.start (z : Readout A Y V p G w T C L k K α b price σ R)
    (f : Floor A Y U F p C c D ρ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (q : Limits n L α R r) (h : Prices n C L price σ r)
    (v : ℝ) (hv : 0 < v) (hv' : v ≤ tolerance k) :
    r^4 ≤ time A p F (2*k) v (n^2) := by
  apply (Nat.le_ceil (r^4)).trans (f.early_return q.horizon ?_)
  intro t ht hret
  obtain ⟨y, _, hy⟩ := z.early f hc hs q.alpha hv.le (tolerance_bound z.count hv')
    t hret (q.early_gap h z.positive z.constant ht)
  exact ⟨y, hy⟩

def Readout.trial (z : Readout A Y V p G w T C L k K α b price σ R)
    (f : Floor A Y U F p C c D ρ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (q : Limits n L α R r) (h : Prices n C L price σ r)
    (a : List ι) (ha : A.fullImage a ⊆ Y)
    (hW : ∀ t : List ι, t.length ≤ L → (↑(Y.card - (A.act Y (t ++ a)).card) : ℝ) ≤ W)
    (hρ : 0 ≤ ρ) (hdrift : ((n^2 : ℕ) : ℝ) * (Y.card * ρ) ≤ 1/r)
    (hrare : (2*W + V.card + D) / Y.card + ρ ≤ 1/8) :
    Trial A (2*k) c (tolerance k) r (n^2) where
  Y := Y
  U := U
  G := F
  p := p
  C := C
  D := D
  ρ := ρ
  E := 2*W + V.card
  L₀ := 16 * (64 * (R + 2) * (1 + price * ((C : ℝ) + L) + σ) *
    (1 + (n : ℝ)^2 / L) / α + 1) * log (4 * (n : ℝ))
  L₁ := 16 * 64 * (R + 2) * price * C * (1 + (n : ℝ)^2 / L) / α * log (4 * (n : ℝ))
  b := b
  price := price
  σ := σ
  bounds := q.scale
  small := q.states
  floor := f
  start := z.start f hc hs q h
  coding := fun _ hv hu => z.coding f q.coverage hv.le (tolerance_bound z.count hu) a ha hW
  excess := z.excess
  price_pos := z.slope
  price_bound := q.step h (by decide)
  cap := by
    have hk : 1 ≤ (k : ℝ) := by exact_mod_cast z.count
    linarith only [hk, (abs_le.mp z.ratio).2]
  additive := ⟨z.error, q.bill_error h⟩
  error := hρ
  drift := hdrift
  rare := hrare
  exceptions := by
    have : 0 ≤ W := (Nat.cast_nonneg _).trans (hW [] (by simp))
    positivity
  intercept := q.intercept h z.positive z.constant
  slope := q.slope h z.positive z.constant

end Cerny.Rowan
