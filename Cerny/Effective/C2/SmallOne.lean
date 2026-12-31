module

public import Cerny.Main
public import Cerny.Effective.CaseAData
public import Cerny.Effective.Vendor.C2.HighAt

/-!
# Few cheap returns at one size

The count dichotomy of `Cerny.CaseASequence.ordered_dichotomy` and `small_returns` at one
automaton. At one size there is no subsequence: either the log count at `n^{p_d}` exceeds
`n^{1-δ}`, which `high_branch_at` excludes, or it does not, and then the loss of every return
is at most `n^{1-δ}` by the full input of the chart (as in `ordered_dichotomy`). The margin is
the single `δ = diffuseMargin h_d p ξ` of `diffuse_setup`, as in `single_margin`.
-/

@[expose] public section

namespace Cerny.Effective.C2

open Cerny Cerny.Weight Cerny.Rowan Stat Real Cerny.Effective.Scale Cerny.Effective.High Cerny.Effective.Diffuse

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {q : Scale.Point ι}

/-- The loss half of `SmallAt`: `ordered_dichotomy`'s use of `Routed.full_input` at one size. -/
theorem small_loss_one {ρ p ε₀ pd γ : ℝ} (c : ChartOne A q ρ p ε₀) (hc : A.StronglyConnected)
    (hn2 : 2 ≤ n) (h80 : 80 ≤ (n:ℝ) ^ (ε₀ / 4)) (hε₀ : 0 < ε₀) (hγ : ε₀ ≤ γ)
    (hl : 2 + 2 * γ ≤ pd) (hu : pd + 2 * γ ≤ p) :
    ∀ v : List ι, v.length ≤ powerBudget n pd →
      (((A.rank q.B - (A.act (A.fullImage q.B) (v ++ q.B)).card : ℕ) : ℝ) ≤
        (n:ℝ) ^ (1 - γ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨Ω, hΩ, pl, W, H⟩ := c.full_input_of hc hn2 h80 hε₀ (α := 0) hγ (by simp)
  have hf := H pd hl hu
  intro v hv
  apply le_trans _ hf.upper
  apply (Nat.cast_le (α := ℝ)).mpr
  apply hf.loss
  rw [List.length_append, two_mul]
  exact Nat.add_le_add hv (c.good.duration.trans (c.short_le hn1 (by linarith)))


/-- At one size: the returns into the chart at `n^{p_d}`, `p_d = 2 + (p-2)/3`,
are few and cheap at the single margin `δ = diffuseMargin (2 + 2(p-2)/3) p ξ`. -/
theorem small_one {ρ p ε₀ α κ ξ e : ℝ} {k m J : ℕ}
    (c : ChartOne A q ρ p ε₀) (hc : A.StronglyConnected) (hn2 : 2 ≤ n)
    (h80 : 80 ≤ (n:ℝ) ^ (ε₀ / 4)) (hε₀ : 0 < ε₀)
    (hα : 0 < α) (hα1 : α ≤ 1) (hdense : α * n ≤ A.rank q.B)
    (hκ : 0 < κ) (hcong : A.LargeCongruences κ)
    (hp3 : p ≤ 3)  (hξ : 0 < ξ) (hk : 1 ≤ k)
    (F : Draw ι) (hF : ∀ j, (F.word j).length ≤ powerBudget n (2 + (p - 2) / 3))
    (hs : SparseLaw A F.law F.word (powerBudget n ξ) ((n:ℝ) ^ (-ξ)))
        (he : 0 < e) (heδ : e ≤ diffuseMargin (2 + 2 * (p - 2) / 3) p ξ / 24) (heρ : e ≤ ρ / 8)
    (hε₀e : ε₀ ≤ e)
    (hε₀d : ε₀ ≤ 48 * diffuseMargin (2 + 2 * (p - 2) / 3) p ξ) (hεa : ε₀ / 2 ≤ (p - 2) / 3)
    {w : List ι} (hw : A.PriceMinimizer ((n:ℝ) ^ (1 - (3 - e / 2))) w)
    (hratio : |((A.fullImage q.B).card : ℝ) / A.rank w - k| ≤ 1 / 10)
    (hL : (w.length : ℝ) ≤ (n:ℝ) ^ (3 - e))
    (hm : 1 < e / 4 * m) (hJ : 1 ≤ J) (hcJ : 1 / (4 * (J:ℝ)) ≤ lower m k / 8)
    -- size conditions of the diffuse setup
    (hc2 : 2 ≤ (n:ℝ) ^ ((p - 2) / 6))
    (hb₁ : (k:ℝ) ^ 2 ≤ (n:ℝ) ^ diffuseMargin (2 + 2 * (p - 2) / 3) p ξ)
    (hb₂ : 128 ≤ (n:ℝ) ^ diffuseMargin (2 + 2 * (p - 2) / 3) p ξ)
    (hb₃ : 128 * log n ≤ (n:ℝ) ^ diffuseMargin (2 + 2 * (p - 2) / 3) p ξ)
    (hx : 1 / α ≤ (n:ℝ) ^ diffuseMargin (2 + 2 * (p - 2) / 3) p ξ) (he4 : 4 ≤ (n:ℝ) ^ ((p - 2) / 3))
    -- size conditions of the calibration and the base
    (hfloor : 2 * ((m:ℝ) + 7) / α ≤ (n:ℝ) ^ (e / 4)) (hM : (m:ℝ) + 4 ≤ (n:ℝ) ^ (e / 4))
    (hC : 14 * penalty k (radius J) ≤ (n:ℝ) ^ (e / 4))
    (hE : 32 * (J:ℝ) * (m + 4 : ℝ) ≤ (n:ℝ) ^ (e / 4))
    (hr : 1 + 2 * (16 * (k + 1 : ℝ) / lower m k * (2 + k)) ≤ (n:ℝ) ^ (e / 16))
    (hk3 : 3 ≤ (n:ℝ) ^ (diffuseMargin (2 + 2 * (p - 2) / 3) p ξ / 2))
    (hm5 : 5 / lower m k ≤ (n:ℝ) ^ diffuseMargin (2 + 2 * (p - 2) / 3) p ξ)
    -- size conditions of the amplification
    (hs₁ : 3200 / α ≤ (n:ℝ) ^ highLam e p) (hs₂ : 6 ≤ (n:ℝ) ^ highLam e p)
    (hs₃ : 64 * (log n + 1) < (n:ℝ) ^ highLam e p)
    (hs₄ : 1 / κ ≤ (n:ℝ) ^ highLam e p)
    (hs₅ : 16 / (α / 64) ^ (⌊3 / highLam e p⌋₊ + 1) ≤ (n:ℝ) ^ highLam e p)
    -- size conditions of the lists
    (hsp : 800 / α ≤ (n:ℝ) ^ ((p - 2) / 2)) (h10 : 10 ≤ (n:ℝ) ^ (e / 2))
    (hl : 3200 * log n <
      powerBudget n (min (diffuseMargin (2 + 2 * (p - 2) / 3) p ξ / 8) (ρ / 8)) * log 2) :
    SmallAt A q.B (2 + (p - 2) / 3) (diffuseMargin (2 + 2 * (p - 2) / 3) p ξ) := by
  have hp2 : 0 < p - 2 := by linarith
  have hδ1 : diffuseMargin (2 + 2 * (p - 2) / 3) p ξ ≤ (p - 2) / 192 := by
    unfold diffuseMargin
    have := min_le_left ((2 + 2 * (p - 2) / 3 - 2) / 128)
      (min ((p - (2 + 2 * (p - 2) / 3)) / 128) (min (1 / 128) (ξ / 32)))
    linarith
  have hδ0 : 0 < diffuseMargin (2 + 2 * (p - 2) / 3) p ξ :=
    diffuseMargin_pos (by linarith) (by linarith) hξ
  have hep : e * (p - 2) ≤ e := mul_le_of_le_one_right he.le (by linarith)
  refine ⟨?_, small_loss_one c hc hn2 h80 hε₀ (by linarith) (by linarith) (by linarith)⟩
  by_contra hcount
  exact high_branch_at (a := 2 + (p - 2) / 3) (hd := 2 + 2 * (p - 2) / 3) c hc hn2 h80 hε₀
    hα hα1 hdense hκ hcong hp3 (by linarith) (by linarith) (by linarith) hξ hk F hF hs
    (lt_of_not_ge hcount) he heδ heρ hε₀e hε₀d (by linarith) hw hratio hL hm hJ hcJ
    (by rw [show (2 + (p - 2) / 3 - 2) / 2 = (p - 2) / 6 by ring]; exact hc2) hb₁ hb₂ hb₃ hx
    (by rw [show 2 + 2 * (p - 2) / 3 - (2 + (p - 2) / 3) = (p - 2) / 3 by ring]; exact he4)
    hfloor hM hC hE hr hk3 hm5 hs₁ hs₂ hs₃ hs₄ hs₅ hsp h10 hl

end Cerny.Effective.C2
