module

public import Cerny.RowanEnvelope
public import Cerny.RowanMargin

/-!
# Rowan (1)–(8). Physical hypotheses for the last price and first chart
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Stat Finset

universe u

/-- The charged rank inequality is required only on the priced image.
The short test of rank at Y closes back into Y through a. -/
structure Setting {n : ℕ} {ι : Type u} (A : DFA ι (Fin n))
    (Y : Finset (Fin n)) (G : Draw ι) (B d : ℕ) (ρ : ℝ)
    (a w : List ι) (p : ℝ) (k K : ℕ) (β ξ τ : ℝ) : Prop where
  connected : A.StronglyConnected
  sync : A.Synchronizing
  route : Route A Y G B d ρ
  positive : 0 < K
  cutoff : 1 / (K:ℝ) ≤ β/4
  dense : β*n ≤ A.rank w
  ratio : |(Y.card:ℝ) / A.rank w - k| ≤ 1/10
  slope : 0 ≤ p
  price : ∀ v, (A.rank w : ℝ) - (A.act (A.fullImage w) v).card ≤ p * v.length
  short : p * w.length ≤ τ*n
  budget : p * B * (n:ℝ)^(9*ξ) ≤ 1
  display : p * (n:ℝ)^(2-ξ/2) ≤ 1
  mix : ρ * (n:ℝ)^4 ≤ 1
  deficit : d * (n:ℝ)^ξ ≤ Y.card
  chart : A.fullImage a ⊆ Y
  returns : ∀ v : List ι, v.length ≤ powerBudget n (2-ξ) →
    (↑(Y.card - (A.act Y (v ++ a)).card) : ℝ) ≤ τ*n

namespace Setting

variable {n k K B d t : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {G : Draw ι} {a w : List ι}
    {β ξ τ R₀ p ρ : ℝ} (z : Setting A Y G B d ρ a w p k K β ξ τ)

include z

theorem block : p * B * ((n:ℝ)^ξ)^9 ≤ 1 := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm ξ, Nat.cast_ofNat]
  exact z.budget

theorem chart_size (hβ : 0 < β) (hk : 1 ≤ k) :
    β*n/2 ≤ (Y.card:ℝ) := by
  have hn : 0 < n := by simpa using A.card_pos
  have h : 0 < (A.rank w : ℝ) := lt_of_lt_of_le (by positivity) z.dense
  exact physical_lower hk h z.dense z.ratio

theorem margin (q : Envelope n k t β ξ τ R₀)
    (hτ : 0 < τ) (hsmall : (96*k+14:ℝ)*τ ≤ β/2) :
    Margin n B (powerBudget n (2-ξ)) k K (β/4) p (n*ρ) w (A.rank w) := by
  have h₁ : p * B ≤ 1 := (le_mul_of_one_le_right
    (mul_nonneg z.slope (Nat.cast_nonneg _)) (one_le_pow₀ q.limits.one)).trans z.block
  have h₂ : p * powerBudget n (2-ξ) ≤ 1 := (le_mul_of_one_le_right
    (mul_nonneg z.slope (Nat.cast_nonneg _))
    (show 1 ≤ (k+2:ℝ) by linarith only [Nat.cast_nonneg (α := ℝ) k])).trans
    (q.display z.slope z.display)
  have hmix : (n:ℝ)*ρ ≤ 1 := by
    rw [mul_comm]
    exact (q.limits.small_mix z.route.nonneg z.mix).1
  exact price_margin _ _ z.cutoff hsmall (q.base hτ) z.dense hmix h₁ h₂ z.short

theorem losses (q : Envelope n k t β ξ τ R₀) (hτ : 0 < τ) :
    (d:ℝ) ≤ τ*n ∧ Y.card * ρ ≤ τ*n := by
  have hy : Y.card ≤ n := Y.card_le_univ.trans_eq (Fintype.card_fin n)
  refine ⟨q.release hτ hy z.deficit, ?_⟩
  rw [mul_comm _ ρ]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) z.route.nonneg).trans
    ((q.limits.small_mix z.route.nonneg z.mix).1.trans (q.base hτ))

end Setting
end Cerny.Rowan
