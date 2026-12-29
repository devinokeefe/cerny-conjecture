module

public import Cerny.LocalLoss
public import Cerny.SelectorReady
public import Cerny.PhaseLocalGrowth

/-!
# Part 9. Low growth from the local comparisons

The prior uses the bounded comparison window from PhaseLocalGrowth.
All other selector, tuple and schedule parameters are those of Part 3.
The cutoff θmin is independent of the local price exponent.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Local

open Cerny.Phase.Scales

universe u

theorem phase : Phase.{u} := by
  intro δ β hδ hβ
  let k := ⌈1 / δ⌉₊
  let t := (4096 : ℝ) ^ k
  have ht : 0 < t := by unfold t; positivity
  let a := 1 / 200000 / t
  have ha : 0 < a := by unfold a; positivity
  have hmax : (4096 : ℝ) ^ ⌈1 / δ⌉₊ * a < 1 / 100000 := by
    change t * (1 / 200000 / t) < _
    rw [mul_div_cancel₀ _ ht.ne']
    norm_num
  refine ⟨a, a / 200, ha, by positivity, ?_⟩
  intro η _ hη
  filter_upwards [Selector.eventually_local.{u} hδ hβ ha hmax,
    eventually_selector_sizes hδ ha, DFA.eventually_compression_word.{u} hδ ha,
    eventually_gt_atTop 1] with n hsel hs hc hn
  intro ι _ A P U w h
  have hη' : η < a := by linarith only [ha, hη]
  have hp := zero_le_one.trans h.one_le
  have hcost := Selector.initial_cost (n := n) (by exact_mod_cast hn) hη' hp h.price_le
  obtain ⟨j, hj, ⟨S⟩⟩ := hsel ι A P η w h.strong h.sync h.classes h.dense hη' hp h.price_le
    (h.short hcost)
  let θ := (4096 : ℝ) ^ j * a
  have hθ : a ≤ θ := le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
  have hθ' : θ < 1 / 100000 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1 : ℝ) ≤ 4096) hj.le) ha.le).trans_lt hmax
  obtain ⟨z, hden⟩ := hs θ hθ hθ'.le
  have hpow := Real.rpow_le_rpow_of_exponent_le z.n1
    (show η ≤ θ / 200 by linarith only [hθ, hη])
  have hc' := hc ι A (A.fullImage w) h.strong h.dense
  obtain ⟨d, hd⟩ := hc' θ 32 hθ hθ'.le (by norm_num) (by norm_num)
  obtain ⟨c, hd'⟩ := hc' θ 180 hθ hθ'.le (by norm_num) le_rfl
  have hr : (n : ℝ) ≤ (n : ℝ) ^ (θ / 200) * A.rank w := by
    apply (le_mul_of_one_le_left z.npos.le hden).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.dense (by positivity)
  have hp' := h.price_le.trans hpow
  refine ⟨θ, hθ, hθ', z.local_growth rfl rfl (ha.le.trans hθ) h.one_le hp'
    (h.initial_budget.trans hpow) hr S h.strong h.sync hd hd' ?_⟩
  intro v hv
  simpa only [DFA.rank, DFA.fullImage_append] using h.loss_at (z.price_small hp hp') v hv

end Cerny.Local
