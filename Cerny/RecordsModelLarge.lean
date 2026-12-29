module

public import Cerny.RecordsModelMargins
public import Cerny.RecordsModelLift

/-! # Choosing fixed tuple size and a valid number of rounds -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module Filter

universe u

variable {n d m J K M r t H : ℕ} {C α π X β : ℝ}

variable {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a b w D : List ι} {W : Submodule ℚ (Fin n → ℚ)} {ζ : ℝ}

open Real

theorem margins (hζ : 0 < ζ) (hu : 100*ζ ≤ 1) (hc : 1 ≤ C) (ha : 0 < α) :
    ∃ K r : ℕ, 8 ≤ α*K ∧ ∀ᶠ n : ℕ in atTop,
      Margins n (powerBudget n (1-4*ζ)) K r C α (threshold K) ((n:ℝ)^(ζ/10)) := by
  have hv : 0 < ζ/10 := by positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (8/α)
  obtain ⟨r,hr⟩ := exists_nat_gt (1/(ζ/10))
  refine ⟨K,r, ?_,?_⟩
  · rw [mul_comm]; exact ((div_lt_iff₀ ha).mp hK).le
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(ζ/10)) atTop atTop :=
    (tendsto_rpow_atTop hv).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 512), ht.eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop (K:ℝ)), ht.eventually (eventually_ge_atTop (r:ℝ)),
    ht.eventually (eventually_ge_atTop (1/α)), ht.eventually (eventually_ge_atTop (1/threshold K)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with n hx hc' hk' hr' ha' hp' hn
  have hn' := zero_lt_one.trans hn
  have hp := threshold_pos K
  refine ⟨hx,hc,hc',?_,?_,hk',hr',?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ ha).mp ha'
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hp).mp hp'
  · apply le_trans (mul_le_mul_of_nonneg_right (powerBudget_le _) (by positivity))
    rw [← rpow_mul_natCast hn'.le,← rpow_add hn',Nat.cast_ofNat]
    apply le_trans _ (rpow_one (n:ℝ)).le
    exact rpow_le_rpow_of_exponent_le hn.le (by linarith only [hζ])
  · rw [← rpow_mul_natCast hn'.le,Nat.cast_ofNat]
    apply le_trans _ (rpow_one (n:ℝ)).le
    exact rpow_le_rpow_of_exponent_le hn.le (by linarith only [hu])
  · rw [← rpow_mul_natCast hn'.le]
    apply lt_of_le_of_lt (rpow_one (n:ℝ)).symm.le
    apply rpow_lt_rpow_of_exponent_lt hn
    rw [mul_comm]
    exact (div_lt_iff₀ hv).mp hr

end Cerny.Model

