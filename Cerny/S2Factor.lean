module

public import Cerny.S2EndGap

/-!
# S2. Integer factor over the fixed-price physical endpoint

The statistical integer divides the ratio to a subcubic endpoint
selected at a fixed multiplier. The ratio to a last open plateau
can be different and is not the target of this result.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny.Stat

universe u

variable {S : Sequence.{u}} {α δ x P y : ℝ} {F : Family S α δ x}
    {L : (i : ℕ) → List (List (S.Letter i))} {j : ℕ}
    {s : (i : ℕ) → List (S.Letter i)} {C t : ℝ}

theorem subcubic_price {b : ℕ → ℕ} (h : S.Subcubic b) (C : ℝ) :
    Tendsto (fun i => C / (S.n i : ℝ)^2 * b i / S.n i) atTop (𝓝 0) := by
  unfold Sequence.Subcubic at h
  have hu := h.const_mul C
  rw [mul_zero] at hu
  apply hu.congr'
  filter_upwards with i
  have := S.real_size_pos i
  field_simp

namespace Certificate

variable (z : Certificate F P y L)

include z

/-- S2.39. A strictly positive gap from the integers is impossible at
the ratio of statistical to fixed-price terminal density. -/
theorem no_gap (hx : x = (j : ℝ) * y) (hC : 0 ≤ C) (ht : 0 < t)
    (hp : ∀ i, (S.A i).PriceMinimizer (C / (S.n i : ℝ)^2) (s i))
    (hs : S.Subcubic fun i => (s i).length)
    (hr : Tendsto (fun i => ((S.A i).rank (s i) : ℝ) / S.n i) atTop (𝓝 t))
    {g : ℝ} (hg : ∀ k : ℕ, g ≤ |(k : ℝ) - y / t|) : g ≤ 0 := by
  let q := fun i => ((S.A i).rank (s i) : ℝ) / (S.A i).rank (F.chart i).B
  have hq : Tendsto q atTop (𝓝 (t / x)) := by
    apply (hr.div F.density F.positive.ne').congr'
    exact Eventually.of_forall fun i => div_div_div_cancel_right₀ (S.real_size_pos i).ne' _ _
  have hqj := hq.mul_const (j : ℝ)
  have hy := z.positive
  have hx' := F.positive
  have hqj' : t / x * j = t / y := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hx'.ne' hy.ne']
    linarith only [congrArg (fun a => t * a) hx]
  rw [hqj'] at hqj
  have he := ((hqj.mul_const (y / t)).sub_const 1).abs
  rw [div_mul_div_cancel₀ hy.ne', div_self ht.ne', sub_self, abs_zero] at he
  have hleft := ((hqj.mul_const g).sub he).mul hr
  have hsen := z.error (Nat.cast_nonneg j) hx
  have h₁ : Tendsto (fun i => 1 / (S.n i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop S.size_tendsto
  have hcost := subcubic_price ((F.cost.add z.cost).add hs) C
  have hright := (hq.mul hsen).add (h₁.add (hcost.const_mul 2))
  simp only [sub_zero, mul_zero, add_zero] at hleft hright
  have hh : t / y * g * t ≤ 0 := by
    apply le_of_tendsto_of_tendsto' hleft hright
    intro i
    have h := (F.chart i).end_gap (hp i) (by positivity) (L i) (Nat.cast_nonneg j) hg
    have hz := div_le_div_of_nonneg_right h (S.real_size_pos i).le
    rw [mul_div_assoc, add_div, add_div, mul_div_assoc, mul_div_assoc 2] at hz
    exact hz
  by_contra! h
  exact not_lt_of_ge hh (mul_pos (mul_pos (div_pos ht hy) h) ht)

/-- S2.40. The terminal multiplicity is a product with first factor j. -/
theorem terminal_factor (hx : x = (j : ℝ) * y) (hC : 0 ≤ C) (ht : 0 < t)
    (hp : ∀ i, (S.A i).PriceMinimizer (C / (S.n i : ℝ)^2) (s i))
    (hs : S.Subcubic fun i => (s i).length)
    (hr : Tendsto (fun i => ((S.A i).rank (s i) : ℝ) / S.n i) atTop (𝓝 t)) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ y = (ℓ : ℝ) * t ∧ x = (↑(j * ℓ) : ℝ) * t := by
  let u := y / t
  let J := ⌊u⌋₊
  have hu : 0 < u := div_pos z.positive ht
  suffices h : (J : ℝ) = u by
    have hJ : y = (J : ℝ) * t := by rw [h]; exact (div_mul_cancel₀ y ht.ne').symm
    exact ⟨J, Nat.cast_pos.mp (h.symm ▸ hu : (0:ℝ) < J), hJ, by rw [hx, hJ, Nat.cast_mul, mul_assoc]⟩
  have hJ : (J : ℝ) ≤ u := Nat.floor_le hu.le
  by_contra hn
  let g := min (u - J) ((J : ℝ) + 1 - u)
  have hg : 0 < g := lt_min (sub_pos.mpr (lt_of_le_of_ne hJ hn))
    (sub_pos.mpr (Nat.lt_floor_add_one _))
  apply not_lt_of_ge (z.no_gap hx hC ht hp hs hr (g := g) ?_) hg
  intro k
  change g ≤ |(k : ℝ) - u|
  by_cases hk : k ≤ J
  · apply (min_le_left _ _).trans
    apply le_trans _ (neg_le_abs _)
    linarith only [(Nat.cast_le.mpr hk : (k : ℝ) ≤ J)]
  · apply (min_le_right _ _).trans
    apply le_trans _ (le_abs_self _)
    have hu' : (J : ℝ) + 1 ≤ k := by exact_mod_cast (show J + 1 ≤ k by omega)
    linarith only [hu']

end Certificate

end Cerny.Stat
