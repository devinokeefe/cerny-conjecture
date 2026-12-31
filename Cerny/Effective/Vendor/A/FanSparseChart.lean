module

public import Cerny.FanSparseChart
public import Cerny.Effective.Interfaces
public import Cerny.Effective.Vendor.A.Chart
public import Cerny.Effective.Vendor.A.FanSparseScale

/-!
# Case B, Part 6. A common sparse mixer and physical chart

Modified copy of one declaration of `Cerny/FanSparseChart.lean`.
`Chart.eventually_seed` becomes `seed_at`. Its three inputs become:

* `chart_bound_at` for `eventually_chart`, with `e = stableExp α θ₀ / 3`;
* the interface `FansExplicit K` for `Fan.eventually_fans` at `τ = θ₀/32`, with
  `ξ = (α β (θ₀/32) / K)^K` and `r = ⌈K/α⌉`;
* `sparse_scale_at` for `Fan.eventually_scale`.

`Seed` is used from the original.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Chart

open Cerny Cerny.Chart Cerny.Effective

universe u

variable {α β θ₀ : ℝ}

/-- The fan exponent of `seed_at`. -/
def seedFan (K : ℕ) (α β θ₀ : ℝ) : ℝ := (α * β * (θ₀ / 32) / K) ^ K

theorem seedFan_pos {K : ℕ} (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β) (h₀ : 0 < θ₀) :
    0 < seedFan K α β θ₀ := by
  unfold seedFan; positivity

/-- B6.2.14 at one size. -/
theorem seed_at {K : ℕ} (hK : 0 < K) (hF : FansExplicit.{u} K) (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (h₀ : 0 < θ₀) (ht : θ₀ ≤ 1 / 100000) {n : ℕ}
    (hn : 2 ≤ n) (hsbig : 22 ≤ (n : ℝ) ^ (stableExp α θ₀ / 2))
    (hidx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp α θ₀ / 2) ∧ n ≤ 2 ^ (2 ^ i))
    (hbig : 32 < (n : ℝ) ^ (θ₀ / 16 / 2))
    (hcost : (growthSteps θ₀ : ℝ) ≤ (n : ℝ) ^ (θ₀ / 16 / 2))
    (hgain : 2 / α ≤ (n : ℝ) ^ (θ₀ / 16 / 2))
    (hi : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp α θ₀ / 3) ∧ n ≤ 2 ^ (2 ^ i))
    (hcbig : 6 ≤ (n : ℝ) ^ (stableExp α θ₀ / 3))
    (hlarge : 1 / α < (n : ℝ) ^ (stableExp α θ₀ / 3))
    (hratio : 2 * (443 + 2 / α) ≤ (n : ℝ) ^ (stableExp α θ₀ / 3))
    (hrare : (2 : ℝ) ^ controlCount α * (1 + 2 / (α / 100 * α)) ≤
      (n : ℝ) ^ (stableExp α θ₀ / 3))
    (htcost : 400 / α ≤ (n : ℝ) ^ θ₀)
    (hfan : big K (α * β * (θ₀ / 32) / K) ≤ n)
    (hscale : Real.exp 1 * (⌈(K : ℝ) / α⌉₊ : ℕ) ≤ (n : ℝ) ^ (seedFan K α β θ₀ / 2))
    (hsb : 32 < (n : ℝ) ^ (θ₀ / 32)) :
    ∀ (ι : Type u) (A : DFA ι (Fin n)) (η P : ℝ) (w : List ι),
      η ≤ θ₀ → A.PhaseInput α β η P w →
      ∀ θ : ℝ, θ₀ ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      ∃ (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (W : Ω → List ι),
        Nonempty (Seed A (A.fullImage w) d W α θ₀ θ (stableExp α θ₀ / 3) (seedFan K α β θ₀)
          (P / (n : ℝ)^2) ((n : ℝ)^η)) := by
  set ξ := seedFan K α β θ₀ with hξ_def
  have hξ : 0 < ξ := seedFan_pos hK hα hβ h₀
  set r := ⌈(K : ℝ) / α⌉₊ with hr_def
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have ha := chart_bound_at.{u, 0} hα h₀ ht hn hsbig hidx hbig hcost hgain hi hcbig hlarge hratio
    hrare htcost
  have hc := Cerny.Effective.Fan.sparse_scale_at r h₀ hξ hscale hsb hn
  intro ι A η P w hη h θ hθ hθ' hg
  obtain ⟨hi, hm, hp, hphys⟩ := ha ι A β η P w hη h θ hθ hθ' hg
  have hs := hc θ hθ hθ'
  have hf := (Nat.le_add_right _ _).trans hs.routes
  have hp' := hp.mono ((hf.trans hs.short).trans
    ((Nat.le_add_left _ n).trans hs.protection))
  obtain ⟨hd₀, hbranch⟩ := hF (θ₀ / 32) β α hα hα1 hβ hβ1 (by positivity) (by linarith) n hfan
    ι A (A.fullImage w) h.strong h.sync h.classes h.dense hp'
  have hd : n ≤ (A.fullImage w).card * r := by
    have h1 : (K : ℝ) / α ≤ r := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ (A.fullImage w).card * r :=
      hd₀.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    exact_mod_cast h2
  obtain ⟨Ω, hΩ, d, W, hl, hw, hsp⟩ := hs.sparse_mixer hr h.strong hd hp hg hbranch hm
  obtain ⟨X, t, hrisk⟩ := hphys Ω d W hl hw
  exact ⟨Ω, hΩ, d, W, ⟨X, t, hrisk, hi, hp, hl, hw, hsp,
    fun x y hxy => Fan.longer (hbranch x y hxy) hf, hs.fan_length.trans hf, hs.mix⟩⟩

end Cerny.Effective.Chart
