module

public import Cerny.LocalSeed
public import Cerny.Effective.Interfaces
public import Cerny.Effective.Vendor.A.ChartWindow
public import Cerny.Effective.Vendor.A.ChartLimit
public import Cerny.Effective.Vendor.A.ChartLowGrowth
public import Cerny.Effective.Vendor.A.ChartCost
public import Cerny.Effective.Vendor.A.FanSparseScale
public import Cerny.Effective.Vendor.A.FanSparseChart

/-!
# Part 9. The seed for the local contradiction

Modified copy of `Cerny/LocalSeed.lean`: `eventually_seed` (the statement `HasSeed`) becomes
`local_seed_at`, at one size `n`. As in `seed_at`: `e = stableExp α θ₀ / 3`, the fans come from
the interface `FansExplicit K` at `τ = θ₀/32` with `ξ = seedFan K α β θ₀` and `r = ⌈K/α⌉`, and
the inputs of `filter_upwards` (`stable_image_at`, `control_at`, `lowGrowth_laws_at`,
`sparse_scale_at`, `terminal_cost_at`, `1 < n`) become their size conditions. `return_loss` is
used from the original.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Local

open Cerny Cerny.Local Cerny.Chart Cerny.Effective Cerny.Effective.Chart

universe u

theorem local_seed_at {K : ℕ} (hK : 0 < K) (hF : FansExplicit.{u} K) {α β θ₀ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (h₀ : 0 < θ₀)
    (ht : θ₀ ≤ 1 / 100000) {n : ℕ}
    (hn2 : 2 ≤ n) (hsbig : 22 ≤ (n : ℝ) ^ (stableExp α θ₀ / 2))
    (hidx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp α θ₀ / 2) ∧ n ≤ 2 ^ (2 ^ i))
    (hbig : 32 < (n : ℝ) ^ (θ₀ / 16 / 2))
    (hgcost : (growthSteps θ₀ : ℝ) ≤ (n : ℝ) ^ (θ₀ / 16 / 2))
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
    ∀ (ι : Type u) (A : DFA ι (Fin n)) (η P U : ℝ) (w : List ι),
      η ≤ θ₀ → A.LocalInput α β η P U w →
      ∀ θ : ℝ, θ₀ ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      ∃ (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (W : Ω → List ι),
        ∃ q : Chart.Seed A (A.fullImage w) d W α θ₀ θ (stableExp α θ₀ / 3) (seedFan K α β θ₀)
          (P / (n : ℝ)^2) ((n : ℝ)^η),
          P / (n:ℝ)^2 * q.terminal.ℓ.length ≤ U + P / (n:ℝ)^2 * w.length := by
  set d₀ := stableExp α θ₀ with hd₀
  have hd : 0 < d₀ := stableExp_pos h₀
  have hd' : d₀ ≤ θ₀ := stableExp_le h₀
  let e := d₀ / 3
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ θ₀ := by unfold e; linarith only [hd, hd']
  set ξ := seedFan K α β θ₀ with hξ_def
  have hξ : 0 < ξ := seedFan_pos hK hα hβ h₀
  set r := ⌈(K : ℝ) / α⌉₊ with hr_def
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have him := stable_image_at.{u} hα h₀ ht (by omega) hsbig hidx
  have hctl := control_at hα (by linarith only [hd', ht]) hi (by omega) hcbig hlarge hratio hrare
  have hlaw := lowGrowth_laws_at.{u} hα h₀ hn2 hbig hgcost hgain
  have hscale := Cerny.Effective.Fan.sparse_scale_at r h₀ hξ hscale hsb hn2
  have hcost := terminal_cost_at hα h₀ ht (show 1 < n by omega) htcost
  have hn : 1 < n := by omega
  have hfan' : ∀ (ι : Type u) (A : DFA ι (Fin n)) (R : Finset (Fin n)),
      A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
      α * n ≤ (R.card : ℝ) → A.Protected R ⌊(n : ℝ) ^ (1 + θ₀ / 32)⌋₊ →
      n ≤ R.card * r ∧
      ∀ x y, x ≠ y → A.FanAt x y R (Fan.size n ξ) ⌊(n : ℝ) ^ (1 + θ₀ / 32)⌋₊ := by
    intro ι A R hc hs hcl hR hp
    obtain ⟨hd₁, hb⟩ := hF (θ₀ / 32) β α hα hα1 hβ hβ1 (by positivity) (by linarith) n hfan
      ι A R hc hs hcl hR hp
    refine ⟨?_, hb⟩
    have h1 : (K : ℝ) / α ≤ r := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ R.card * r := hd₁.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    exact_mod_cast h2
  intro ι A η P U w hη h θ hθ hθ' hg
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have hP := zero_le_one.trans h.one_le
  have hpr := Selector.initial_cost (a := 18 * θ₀) hn1
    (by linarith only [hη, h₀]) hP h.price_le
  have hp : A.Protected (A.fullImage w) (protectionBudget n θ₀) := h.protected_image hpr
  have hpr' := Selector.initial_cost (a := 20 * θ) hn1
    (by linarith only [hη, h₀, hθ]) hP h.price_le
  obtain ⟨hi, hm⟩ := hlaw ι A (A.fullImage w) h.strong h.dense θ hθ hθ' hg
    (h.protected_image hpr')
  have htime : mixerBudget n θ ≤ powerBudget n (2 - 19 * θ₀) := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith only [h₀, hθ])
  obtain ⟨q₀⟩ := him ι A _ _ h.strong h.dense hp htime hm
  obtain ⟨c⟩ := hctl
  have hs := hscale θ hθ hθ'
  have hf := (Nat.le_add_right _ _).trans hs.routes
  have hp' := hp.mono ((hf.trans hs.short).trans
    ((Nat.le_add_left _ n).trans hs.protection))
  obtain ⟨hden, hbranch⟩ := hfan' ι A (A.fullImage w) h.strong h.sync h.classes h.dense hp'
  obtain ⟨Ω, hΩ, d, W, hl, hw, hsp⟩ := hs.sparse_mixer hr h.strong hden hp hg hbranch hm
  obtain ⟨q⟩ := c.physical q₀ h.dense hp (return_loss hn1 hη h₀ ht hd' h) hl hw
  have hcard : ((A.fullImage w).card : ℝ) ≤ n := by
    exact_mod_cast (A.rank_le_card w).trans_eq (Fintype.card_fin n)
  have hp0 := h.nonneg_price
  obtain ⟨hC, hrate⟩ := hcost P η e _ hP h.price_le hη he' hcard
  have hroom : 9 * q.L + q.B ≤ protectionBudget n θ₀ := by
    have hq := q.room
    unfold protectionBudget
    omega
  have hcov := q.cover
  have hw' (i : Ω) : P / (n : ℝ) ^ 2 * (W i).length ≤ 1 := by
    specialize hl i
    apply le_trans _ hC
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hp0
  have hτ : 0 < α / 100 := by positivity
  obtain ⟨t, hlen⟩ := terminal_surplus d hp0 hτ.le h.nonneg h.budget hw' h.surplus
  refine ⟨Ω, hΩ, d, W, ⟨q, t, ?_, hi, hp, hl, hw, hsp,
    fun x y hxy => Fan.longer (hbranch x y hxy) hf, hs.fan_length.trans hf, hs.mix⟩, hlen⟩
  intro Y hY v hv
  have hα' : α ≤ 1 := (mul_le_mul_iff_left₀ (zero_lt_one.trans hn1)).mp
    (by rw [one_mul]; exact h.dense.trans hcard)
  have hshort := q.short
  have hbad := t.overfull q (A.fullImage_nonempty w) hw hl hp0 hC
    (by linarith only [hα']) hY v (by omega)
  exact (mul_le_mul_iff_right₀ hτ).mp (hbad.trans hrate)

end Cerny.Effective.Local
