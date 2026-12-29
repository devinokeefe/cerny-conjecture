module

public import Cerny.FourTransferGap
public import Cerny.FourTransfer

/-! # Coupling (68). Uniform power savings in the ordered return count -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan
open scoped Classical

universe u

variable {n B d t h T C k L r : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {a b v w : List ι} {α ρ D E F : ℝ} {G : Draw ι}
    {Y U X Z : Finset (Fin n)}

open Real Filter
open scoped Topology

variable {ζ : ℝ}

theorem pattern_log (hn : 2 ≤ (n:ℝ))
    (hl : 4*log n ≤ (n:ℝ)^ζ) :
    (powerBudget n (1-2*ζ):ℝ) * log (1+(n:ℝ)^3) ≤ (n:ℝ)^(1-ζ) := by
  have hp := (by norm_num : (0:ℝ)<2).trans_le hn
  have hc : 1 ≤ (n:ℝ)^3 := one_le_pow₀ (by linarith only [hn])
  have he : 1+(n:ℝ)^3 ≤ (n:ℝ)^4 := by
    linarith only [hc,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (n:ℝ)^3)]
  have hb := log_le_log (by positivity) he
  rw [log_pow,Nat.cast_ofNat] at hb
  refine (mul_le_mul_of_nonneg_left (hb.trans hl) (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (powerBudget_le _) (by positivity)).trans_eq ?_
  rw [← rpow_add hp,show 1-2*ζ+ζ=1-ζ by ring]

theorem stop_budget (hn : 1 ≤ (n:ℝ)) (hζ : 0 < ζ) :
    powerBudget n (1-7*ζ) * powerBudget n (1+ζ/2) ≤ powerBudget n (2-6*ζ) ∧
    powerBudget n (2-6*ζ) ≤ n^2 ∧ powerBudget n (1-7*ζ) ≤ n := by
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    refine (mul_le_mul (powerBudget_le _) (powerBudget_le _) (by positivity)
      (by positivity)).trans ?_
    rw [← rpow_add (zero_lt_one.trans_le hn)]
    exact rpow_le_rpow_of_exponent_le hn (by linarith only [hζ])
  · apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_pow,← rpow_two]
    exact (powerBudget_le _).trans (rpow_le_rpow_of_exponent_le hn (by linarith only [hζ]))
  · apply (Nat.cast_le (α:=ℝ)).mp
    refine (powerBudget_le _).trans ?_
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn
      (show 1-7*ζ ≤ 1 by linarith only [hζ])

theorem scaled_transfer (htr : Transfer.{u}) : ScaledTransfer.{u} := by
  intro ζ α hζ hu hα
  have hpow := (tendsto_rpow_atTop hζ).comp tendsto_natCast_atTop_atTop
  have hpow' := (tendsto_rpow_atTop (show 0 < 2*ζ by positivity)).comp
    tendsto_natCast_atTop_atTop
  have hlog := (isLittleO_log_rpow_atTop hζ).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    hpow.eventually (eventually_ge_atTop 2),hpow'.eventually (eventually_ge_atTop (400/α)),
    hlog.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with n hn hb hm hl
  intro ι A B d t h a b G ρ g hr hd hρ hp ht hc hloss hfast
  have hn' : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hi (p) (h : ζ ≤ p) : (n:ℝ)^p ≤ 2 * powerBudget n p :=
    floor_half ((show 2 ≤ (n:ℝ)^ζ from hb).trans (rpow_le_rpow_of_exponent_le hn' h))
  have hC : 0 < powerBudget n (4*ζ) := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow hn' (by positivity)
  obtain ⟨hL,hT,hk⟩ := stop_budget hn' hζ
  have hgap := gap_power hn' hζ hα hm
    (hi (1-7*ζ) (by linarith only [hζ,hu]))
    (hi (4*ζ) (by linarith only [hζ])) (powerBudget_le _)
    (hi (1-2*ζ) (by linarith only [hζ,hu])) (fee_power hn' hu hd hρ)
  have hk' := hk.trans (Nat.le_mul_of_pos_right n hC)
  refine (htr g hα hr hC hk' hp (hL.trans hT) hL ht hc hloss hfast hgap).trans
    (pattern_log hn ?_)
  change log n/(n:ℝ)^ζ < 1/4 at hl
  have hn₀ := zero_lt_one.trans_le hn'
  linarith only [(div_lt_iff₀ (by positivity : 0 < (n:ℝ)^ζ)).mp hl]

theorem ordered_transfer : ScaledTransfer.{u} := scaled_transfer transfer

end Cerny.Four
