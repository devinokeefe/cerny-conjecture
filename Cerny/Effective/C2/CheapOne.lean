module

public import Cerny.Main
public import Cerny.Effective.CaseAData
public import Cerny.Effective.C2.GaugeC2

/-!
# The sub-quadratic mixer at one size

`Cerny.CaseASequence.SmallReturns.cheap` at one automaton, with `σ` and `j` explicit
(`σ = min(1/100, γ/80)`, `j = ⌊12/σ⌋₊ + 1`) and the `∀ᶠ` inputs as
hypotheses: `Short.eventual_scale` becomes `scale_at`, the count and loss bounds are `SmallAt`,
the pair choice `Short.eventual_pair` is an input (`pair_choice_at` at one size),
and the chart density is `α n ≤ rank B`.
-/

@[expose] public section

namespace Cerny.Effective.C2

open Cerny Cerny.Short Real

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}

/-- `Cerny.Short.eventual_scale` at one size. -/
theorem scale_at {σ : ℝ} (hσ : 0 < σ) (hm : σ ≤ 1/50) (hn : 2 ≤ n)
    (h1000 : 1000 ≤ (n:ℝ) ^ σ) (hlog : 2 * Real.log n ≤ (n:ℝ) ^ σ) :
    Short.Scale n ((n:ℝ) ^ σ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  refine ⟨h1000, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hp.le]
    have ha := Real.rpow_le_rpow_of_exponent_le hn1
      (by norm_num; linarith only [hm] : σ * ((50:ℕ):ℝ) ≤ 1)
    rwa [Real.rpow_one] at ha
  apply le_trans (Real.log_le_log (by positivity)
    (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith only [hn2]))
  rw [Real.log_pow, Nat.cast_ofNat]
  exact hlog

/-- `Cerny.CaseASequence.SmallReturns.cheap` at one size. -/
theorem cheap_one {B : List ι} {p γ σ α : ℝ} {j : ℕ} (hc : A.StronglyConnected) (hn : 2 ≤ n)
    (hsmall : SmallAt A B p γ) (hp : 2 ≤ p) (hσ : 0 < σ) (hσ50 : σ ≤ 1/50)
    (hm : 40 * σ ≤ γ)
    (hpair : PairChoice A B (n ^ 2) (powerBudget n (1 + σ)))
    (hα : 0 < α) (hdense : α * n ≤ A.rank B)
    (hj : 0 < j) (hsj : 12 ≤ σ * j)
    (h1000 : 1000 ≤ (n:ℝ) ^ σ) (hlog : 2 * Real.log n ≤ (n:ℝ) ^ σ)
    (hb : 4 * (j:ℝ) ≤ (n:ℝ) ^ σ) (hr : 4 / (α / 2) ^ 2 ≤ (n:ℝ) ^ σ)
    (hu : 4 / α ≤ (n:ℝ) ^ σ) :
    HasMixer A (powerBudget n (2 - σ)) ((n:ℝ) ^ (-12:ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have s := scale_at hσ hσ50 hn h1000 hlog
  have hm' := power_margin hn1 hm
  have hy : 3 * α / 4 < (A.rank B : ℝ) / n := by
    rw [lt_div_iff₀ hn0]; nlinarith
  have hd := s.dense (b := B) (A := A) hα hu hy
  have hl : (powerBudget n (1+σ):ℝ) ≤ (n:ℝ)*(n:ℝ)^σ := by
    simpa only [Real.rpow_add hn0, Real.rpow_one] using (powerBudget_le (n:=n) (1+σ))
  have hz : n^2 ≤ powerBudget n p := by
    apply Nat.le_floor
    rw [Nat.cast_pow, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hp
  have hw := s.mixer hl hz hpair (hsmall.count.trans hm')
    (fun v hv => (hsmall.loss v hv).trans hm') hc (half_pos hα) hd
  exact s.amplify hl hw hj (half_pos hα) hsj hb ((div_le_iff₀ (by positivity)).mp hr)

/-- The mixer exponent `σ = min(1/100, γ/80)`. -/
noncomputable def cheapSigma (γ : ℝ) : ℝ := min (1 / 100) (γ / 80)

/-- `cheap_one` above one threshold: for `s ≤ γ`, `s ≤ α` the size conditions all hold once
`big 200 s ≤ n`. The mixer has length `n^{2-σ}` with `σ = cheapSigma γ ≥ s/100`. -/
theorem cheap_gauge {B : List ι} {p γ α s : ℝ} (hs : 0 < s) (hsγ : s ≤ γ) (hsα : s ≤ α)
    (hγ1 : γ ≤ 1) (hα1 : α ≤ 1) (hn : big 200 s ≤ n) (hc : A.StronglyConnected)
    (hsmall : SmallAt A B p γ) (hp : 2 ≤ p)
    (hpair : PairChoice A B (n ^ 2) (powerBudget n (1 + cheapSigma γ)))
    (hdense : α * n ≤ A.rank B) :
    HasMixer A (powerBudget n (2 - cheapSigma γ)) ((n:ℝ) ^ (-12:ℝ)) := by
  set σ := cheapSigma γ with hσ_def
  have hs1 : s ≤ 1 := hsγ.trans hγ1
  have hα : 0 < α := lt_of_lt_of_le hs hsα
  have hσ0 : 0 < σ := lt_min (by norm_num) (by linarith)
  have hσ50 : σ ≤ 1 / 50 := (min_le_left _ _).trans (by norm_num)
  have hσγ : 40 * σ ≤ γ := by
    have h : σ ≤ γ / 80 := min_le_right _ _
    linarith
  have hσs : s / ((100 : ℕ) : ℝ) ≤ σ := by
    refine le_min ?_ ?_ <;> push_cast <;> [linarith; linarith]
  set j := ⌊12 / σ⌋₊ + 1 with hj_def
  have hj12 : 12 / σ < j := by rw [hj_def]; push_cast; exact Nat.lt_floor_add_one _
  have hsj : 12 ≤ σ * j := by rw [div_lt_iff₀ hσ0] at hj12; linarith
  have hjle : (j : ℝ) ≤ 1201 / s := by
    have h1 : (j : ℝ) ≤ 12 / σ + 1 := by
      rw [hj_def]; push_cast; linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ 12 / σ)]
    have h2 : 12 / σ ≤ 1200 / s := by
      rw [div_le_div_iff₀ hσ0 hs]; push_cast at hσs
      rw [div_le_iff₀ (by norm_num)] at hσs; linarith
    have h3 : (1 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
    have : 1201 / s = 1200 / s + 1 / s := by ring
    linarith
  have hbig : ((100 : ℕ) : ℝ) / s ≥ 100 := by
    push_cast; rw [ge_iff_le, le_div_iff₀ hs]; linarith
  have hsq : (10000 : ℝ) / s ^ 2 = (((100 : ℕ) : ℝ) / s) ^ 2 := by push_cast; ring
  have hinv : (1 : ℝ) / s ≤ 1 / s ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have up : ∀ L : ℝ, 1 ≤ L → L ≤ 10000 / s ^ 2 → L ≤ (n:ℝ) ^ σ := fun L h1 h2 =>
    pow_ge_of_big (K := 200) (a := 100) (c := 2) (by norm_num) (by norm_num) (by norm_num)
      hs hs1 hσs h1 (h2.trans_eq hsq) hn
  have h1000 : 1000 ≤ (n:ℝ) ^ σ := up 1000 (by norm_num) (by
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hlog : 2 * Real.log n ≤ (n:ℝ) ^ σ :=
    log_le_of_big (K := 200) (a := 100) (c := 1) (by norm_num) (by norm_num) (by norm_num)
      hs hs1 hσs (by norm_num) (by rw [pow_one]; linarith) hn
  have hn2 : 2 ≤ n := by
    have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_exp (by positivity)) hn
    have : (n:ℝ) ^ σ ≤ n := by
      calc (n:ℝ) ^ σ ≤ (n:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = n := Real.rpow_one _
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  refine cheap_one hc hn2 hsmall hp hσ0 hσ50 hσγ hpair hα hdense (by omega) hsj h1000 hlog
    (up _ (by have : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
              linarith) ?_)
    (up _ ?_ ?_) (up _ ?_ ?_)
  · have : 4 * (1201 / s) ≤ 10000 / s ^ 2 := by
      rw [show 4 * (1201 / s) = 4804 * (1 / s) by ring,
        show (10000 : ℝ) / s ^ 2 = 10000 * (1 / s ^ 2) by ring]
      nlinarith [hinv, show (0:ℝ) ≤ 1 / s by positivity]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have : α ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · rw [div_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : s ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hs.le hsα 2
    nlinarith
  · rw [le_div_iff₀ hα]; linarith
  · rw [div_le_div_iff₀ hα (by positivity)]
    have : s ^ 2 ≤ s := by nlinarith
    nlinarith

end Cerny.Effective.C2
