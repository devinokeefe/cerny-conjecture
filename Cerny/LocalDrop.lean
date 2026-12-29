module

public import Cerny.LocalWindow
public import Cerny.LocalMargin
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Part 9. Deduction at ratios slightly above two

The local price cutoff uses exponent η. The desired rank-drop
conclusion then holds with exponent η/6. All budgets here are real
numbers, with floors taken only by the minimum-rank evaluations.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Local

universe u

variable {ι : Type u} {n : ℕ} {A : DFA ι (Fin n)}
    {α β η ρ s H : ℝ}

theorem input_of_small_drop
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (hβ : A.LargeCongruences β)
    (hn : 0 < (n : ℝ)) (he : ρ * 6 = η)
    (hx : 12 ≤ (n : ℝ) ^ ρ)
    (hH : (n : ℝ) ^ (2 - ρ) ≤ H) (h₀ : 0 ≤ s) (h₁ : s ≤ (n : ℝ) ^ (2 + ρ))
    (hgap : (2 + (n : ℝ) ^ (-ρ)) * s ≤ H) (hd : α * n ≤ (A.minRank ⌊H⌋₊ : ℝ))
    (hsmall : (A.minRank ⌊s⌋₊ : ℝ) - A.minRank ⌊H⌋₊ ≤ (n : ℝ) ^ ρ) :
    ∃ P U : ℝ, ∃ w : List ι, A.LocalInput α β η P U w := by
  let x := (n : ℝ) ^ ρ
  let P := x ^ 4
  let p := P / (n : ℝ) ^ 2
  have hx' : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 12).trans hx
  have hP : 1 ≤ P := one_le_pow₀ hx'
  have hp : 0 < p := div_pos (zero_lt_one.trans_le hP) (by positivity)
  have heq : x ^ 6 = (n : ℝ) ^ η := by
    unfold x
    rw [← Real.rpow_mul_natCast hn.le]
    push_cast
    rw [he]
  rw [Real.rpow_sub hn, Real.rpow_two] at hH
  rw [Real.rpow_add hn, Real.rpow_two] at h₁
  rw [Real.rpow_neg hn.le] at hgap
  obtain ⟨hsH, hmargin, hsize⟩ := price_margin hn hx hH h₀ h₁ hgap
  obtain ⟨w, hw⟩ := exists_window A hp.le (h₀.trans hsH)
  let U := (A.rank w : ℝ) - A.minRank ⌊H⌋₊
  have hU : 0 ≤ U := hw.surplus_nonneg
  have hic : U + p * w.length ≤ x + p * s :=
    (hw.compare hp.le h₀ hsH).trans (add_le_add hsmall le_rfl)
  have hfit : U + p * w.length + 4 ≤ p * H / 2 :=
    (add_le_add hic le_rfl).trans hmargin
  refine ⟨P, U, w, hc, hs, hβ, hP, hd.trans (sub_nonneg.mp hU),
    (pow_le_pow_right₀ hx' (by decide : 4 ≤ 6)).trans_eq heq, hU,
    ((add_le_add le_rfl hic).trans hsize).trans_eq heq, ?_, ?_, ?_⟩
  · intro v hv
    exact (hw.rank_loss v (hw.fits hp hfit hv)).1
  · intro v hv
    have hcost : p * v.length ≤ U + p * w.length + 4 :=
      hv.trans (by linarith only [hU, mul_nonneg hp.le (Nat.cast_nonneg w.length : 0 ≤ (w.length : ℝ))])
    exact (hw.rank_loss v (hw.fits hp hfit hcost)).2.1
  · intro v hv
    exact (hw.rank_loss v (hw.fits hp hfit hv)).2.2

theorem drop_of_exclusion (h : Exclusion.{u}) : Drop.{u} := by
  intro α β hα hβ
  obtain ⟨η, hη, hex⟩ := h α β hα hβ
  let ρ := η / 6
  have hr : 0 < ρ := by unfold ρ; positivity
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ ρ) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hex.and
    ((eventually_gt_atTop 0).and (hl.eventually (eventually_ge_atTop 12))))
  refine ⟨ρ, hr, n₀, ?_⟩
  intro n hn ι _ A hc hs hclasses s H hH h₀ h₁ hgap hd
  obtain ⟨hx, hn', hbig⟩ := hn₀ n hn
  by_contra! hsmall
  obtain ⟨P, U, w, hw⟩ := input_of_small_drop (η := η)
    hc hs hclasses (Nat.cast_pos.mpr hn') (by unfold ρ; ring)
    hbig hH h₀ h₁ hgap hd hsmall
  exact hx ι A P U w hw

end Cerny.Local
