module

public import Cerny.RecordsFourDensity

/-! # Fixed suffix. The uniform dispersion estimate of (21) -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module Rowan Stat

variable {n t B d : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {G : Draw ι} {X C F S T Z : Finset (Fin n)}
    {W U : Submodule R (Fin n → R)} {τ ρ a : ℝ} {w : List ι}

theorem disperse (g : Route A X G B d ρ) (hw : carrier W ⊆ X)
    (hs : X.card < 2*(carrier W).card) (hW : ChartStable A X W)
    (ht : (100*(ρ + (d+1:ℝ)/X.card))^t * n < 1)
    (hsmall : 100*(t+1:ℝ)*(X.card*ρ + d + 1) ≤ X.card) :
    ∃ J, Short A X (t*B) (t*d) J ∧
      ∀ S : Finset (Fin n), X.card * (finrank R (spaceOn (W.map (push R A J)) S):ℝ) ≤
        1000*(t+1:ℝ)*(S.card + X.card*ρ + d + 1)*finrank R (W.map (push R A J)) := by
  obtain ⟨τ,C,F,m⟩ := median hw hs
  have hρ := g.nonneg
  have hx := g.positive
  have he := m.missing g hw hW
  let a := 100*(ρ+(d+1:ℝ)/X.card)
  have ha : 0 ≤ a := by unfold a; positivity
  have h₁ : ρ + (2*d + ((X\F).card:ℝ))/X.card ≤ a := by
    unfold a
    field_simp
    linarith only [he, mul_nonneg hx.le hρ, (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hc : ((X\F).card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _ |>.trans_eq (Fintype.card_fin _))
  obtain ⟨J,hJ,htrim⟩ := m.trim g hW ha h₁ t (X\F) Subset.rfl
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (pow_nonneg ha _)) ht)
  let D := X.card*ρ + d + 1
  have hd : (d:ℝ) ≤ D := by unfold D; linarith only [mul_nonneg hx.le hρ]
  have hd' : 0 ≤ D := by unfold D; positivity
  have h₂ : ((X\F).card:ℝ) ≤ 16*D := by
    unfold D
    linarith only [he,mul_nonneg hx.le hρ]
  change 100*(t+1:ℝ)*D ≤ X.card at hsmall
  have ht₀ := (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  have hl : 4*((X\F).card + 2*(↑(t*d):ℝ)) ≤ X.card := by
    rw [Nat.cast_mul]
    linarith only [h₂, hd', hsmall, mul_le_mul_of_nonneg_left hd ht₀, mul_nonneg ht₀ hd']
  have hlow := m.lower hw hJ hl
  refine ⟨J,hJ,fun S => ?_⟩
  have hu := m.upper hw hJ htrim S
  have h₃ : 2*(t:ℝ)*d + S.card + t*((X\F).card:ℝ) ≤
      125*(t+1:ℝ)*(S.card + X.card*ρ + d + 1) := by
    rw [show S.card + X.card*ρ + d + 1 = S.card + D by unfold D; ring]
    have hs₀ : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_left h₂ ht₀, mul_le_mul_of_nonneg_left hd ht₀,
      hd', hs₀, mul_nonneg ht₀ hd', mul_nonneg ht₀ hs₀]
  have hh := hu.trans (mul_le_mul_of_nonneg_left h₃
    (mul_nonneg (by norm_num) m.positive.le))
  have h₄ : (0:ℝ) ≤ (t+1:ℝ)*(S.card + X.card*ρ + d + 1) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hh hx.le, mul_le_mul_of_nonneg_left hlow h₄]

end Cerny.Four

