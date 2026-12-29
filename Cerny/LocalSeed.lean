module

public import Cerny.LocalLoss
public import Cerny.PhaseLocalTerminal
public import Cerny.CorrectionLocalSeed

/-!
# Part 9. The seed for the local contradiction

The local comparisons protect all short maps. The loss of each return
through the original word is also controlled. The rank surplus then
keeps the terminal cost below the original comparison budget.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Local

open Cerny.Chart

universe u

theorem return_loss {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {α β η P U d θ₀ : ℝ} {w : List ι}
    (hn : 1 < (n : ℝ)) (hη : η ≤ θ₀) (ht : 0 < θ₀) (ht' : θ₀ ≤ 1 / 100000)
    (hd : d ≤ θ₀) (h : A.LocalInput α β η P U w)
    (v : List ι) (hv : v.length ≤ protectionBudget n θ₀) :
    (A.rank w : ℝ) - A.rank (w ++ (v ++ w)) ≤ n / (n : ℝ) ^ d := by
  have htime : P / (n : ℝ) ^ 2 * protectionBudget n θ₀ < 1 :=
    Selector.initial_cost (n := n) (a := 18 * θ₀) hn
      (by linarith only [hη, ht]) (zero_le_one.trans h.one_le) h.price_le
  apply (h.loss_at htime (v ++ w) (by rw [List.length_append]; omega)).trans
  rw [List.length_append, Nat.cast_add, mul_add]
  have hcost := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) h.nonneg_price).trans htime.le
  apply le_trans (b := (n : ℝ) ^ η) (by linarith only [hcost, h.initial_budget])
  have hpow := Real.rpow_le_rpow_of_exponent_le hn.le
    (show η ≤ 1 - d by linarith only [hη, hd, ht'])
  simpa only [Real.rpow_sub (zero_lt_one.trans hn), Real.rpow_one] using hpow

theorem eventually_seed : HasSeed.{u} := by
  intro α β θ₀ hα hβ h₀ ht
  obtain ⟨d₀, hd, hd', hst⟩ := eventually_stable_image.{u} hα h₀ ht
  let e := d₀ / 3
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ θ₀ := by unfold e; linarith only [hd, hd']
  obtain ⟨r, ξ, hr, hξ, hξ', hfan⟩ :=
    Fan.eventually_fans.{u} hα hβ (show 0 < θ₀ / 32 by positivity)
  refine ⟨e, ξ, he, he', hξ, hξ', ?_⟩
  filter_upwards [hst, eventually_control hα hd (by linarith only [hd', ht]),
    eventually_lowGrowth_laws.{u} hα h₀, hfan, Fan.eventually_scale r h₀ hξ,
    eventually_terminal_cost hα h₀ ht, eventually_gt_atTop 1] with
    n him hctl hlaw hfan' hscale hcost hn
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

end Cerny.Local
