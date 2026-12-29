module

public import Cerny.RecordsIteration

/-!
# S1. Finite hypotheses and conclusions for choosing the return chart

The grid spacings allow the product iteration to finish between
consecutive cuts, and once more before the reference time H. Its
initial and terminal ranks bracket every rank on the grid.
-/

@[expose] public section

noncomputable section

namespace Cerny.RankGrowth

universe u

variable {n : ℕ} {ι : Type u}

structure Grid (A : DFA ι (Fin n)) (s : ℕ → ℕ) (k i H : ℕ) (R : ℝ) : Prop where
  base : n ^ 2 ≤ s 0
  spacing : ∀ j, j < k → 2 ^ i * (s j + n ^ 2) ≤ s (j+1)
  large : 3 ≤ 2 ^ i
  iteration : n ≤ 2 ^ (2 ^ i)
  ratio : 1 ≤ R
  steps : (n : ℝ) ≤ R ^ k
  room : 200 * R * ((2 ^ i * (s k + n ^ 2) : ℕ) : ℝ) ≤ H
  lower : 20 ≤ A.rankR (s k) - A.rankR H
  small : 64 * (A.rankR (s 0) - A.rankR H) ≤ A.rankR H / 2

structure Selected (A : DFA ι (Fin n)) (s : ℕ → ℕ) (k i H T : ℕ) (B : List ι) : Prop where
  left : s 0 ≤ T
  right : T ≤ s k
  short : B.length ≤ T
  optimal : (A.rank B : ℝ) = A.rankR T
  gain : A.rankR (s k) - A.rankR H ≤ A.rankR T - A.rankR H
  excess : 10 * (A.rankR T - A.rankR (2 ^ i * (T + n ^ 2))) ≤ A.rankR T - A.rankR H
  uniform : ∀ H₂ : ℕ, H ≤ H₂ →
    64 * (A.rankR (s 0) - A.rankR H₂) ≤ A.rankR H₂ / 2 →
    ∀ u : ℕ, T ≤ u → u ≤ H₂ →
      A.rankR T - A.rankR u ≤ 1 + 10 * (n : ℝ) * u / H₂
  transfer : ∀ H₂ : ℕ, H ≤ H₂ →
    64 * (A.rankR (s 0) - A.rankR H₂) ≤ A.rankR H₂ / 2 →
    ∀ u : ℕ, H ≤ u → u ≤ H₂ →
      A.rankR T - A.rankR u ≤
        1 + (A.rankR T - A.rankR H) / 10 + 10 * (A.rankR T - A.rankR H₂) * u / H₂

end Cerny.RankGrowth
