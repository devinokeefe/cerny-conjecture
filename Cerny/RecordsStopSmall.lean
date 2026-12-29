module

public import Cerny.RecordsStopSpread

/-!
# Common selector. Uniformly small support at every level

The loss bound on the seed merger and the sparse-pair estimate have
the same constants at every support size. The small-or-large
alternative therefore rules out a first large level.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {K t D : ℕ} {b : List ι} {β ε p₀ τ : ℝ} {Q : Draw ι}

def allowance (m d : ℕ) (ρ : ℝ) := 2 * (m * ρ + 4 * d)

def seedPrice (n : ℕ) (p₀ τ : ℝ) (b : List ι) :=
  p₀ * (n * τ * n.choose 2 + b.length)

theorem Route.small (g : Route A Y G B d ρ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hl : A.LargeCongruences β) (hb : (K:ℝ) < β * n)
    (hret : Q.Returns A Y) (hthin : thinOn A Y Q (2*t) ε)
    (hloss : ∀ i, Y.card - (A.act Y (Q.word i)).card ≤ D)
    (hY : A.fullImage b ⊆ Y)
    (hp : 0 ≤ p₀) (hprice : ∀ v : List ι,
      (Y.card : ℝ) - (A.act Y v).card ≤ p₀ * v.length)
    (hτ : 0 ≤ τ) (hu : τ ≤ 1) (ht : 1 ≤ (t : ℝ) * τ^2)
    (hε : ε ≤ 1/4)
    (hbudget : 4 * (D:ℝ) + 7 * allowance Y.card d ρ +
      8 * seedPrice n p₀ τ b < Y.card) (s : ℕ) :
    ((roots A K Y s).card : ℝ) ≤ allowance Y.card d ρ := by
  induction s with
  | zero =>
    have := g.nonneg
    rw [roots_zero, Finset.card_empty, Nat.cast_zero]
    unfold allowance
    positivity
  | succ s ih =>
    have hz := roots_subset A K Y (s+1)
    rcases g.alternative hz (roots_survive A K Y (s+1)) with h|h
    · exact h
    rw [Finset.card_sdiff_of_subset hz, Nat.cast_sub (Finset.card_le_card hz)] at h
    have ha := spread hc hs hl hb hret hthin hloss s
    have hm := numerous_bound hs hY hp hprice hτ hu ht K s
    have he := mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg (α := ℝ) (roots A K Y (s+1)).card)
    unfold allowance seedPrice at hbudget
    unfold allowance at ih
    exfalso
    linarith only [ha, hm, he, hbudget, ih, h]

end Cerny.Rowan
