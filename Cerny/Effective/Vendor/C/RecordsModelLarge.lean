module

public import Cerny.RecordsModelMargins
public import Cerny.RecordsModelLift

/-!
# Choosing fixed tuple size and a valid number of rounds

Modified copy of `Cerny/RecordsModelLarge.lean`: `Model.margins` becomes `margins_at`. The tuple
size `K` and the round count `r` (with `1/(ζ/10) < r`) are arguments, and `∀ᶠ n` is replaced by
its seven size conditions. The statement no longer contains `8 ≤ α K`; the caller proves it.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Model

open Cerny Cerny.Model

open Stat Four Rowan Finset Module Filter

universe u

variable {n d m J K M r t H : ℕ} {C α π X β : ℝ}

variable {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a b w D : List ι} {W : Submodule ℚ (Fin n → ℚ)} {ζ : ℝ}

open Real

theorem margins_at (hζ : 0 < ζ) (hu : 100*ζ ≤ 1) (hc : 1 ≤ C) (ha : 0 < α)
    (K r : ℕ) (hr : 1/(ζ/10) < r) {n : ℕ}
    (hx : 512 ≤ (n:ℝ)^(ζ/10)) (hc' : C ≤ (n:ℝ)^(ζ/10)) (hk' : (K:ℝ) ≤ (n:ℝ)^(ζ/10))
    (hr' : (r:ℝ) ≤ (n:ℝ)^(ζ/10)) (ha' : 1/α ≤ (n:ℝ)^(ζ/10))
    (hp' : 1/threshold K ≤ (n:ℝ)^(ζ/10)) (hn : 1 < (n:ℝ)) :
      Margins n (powerBudget n (1-4*ζ)) K r C α (threshold K) ((n:ℝ)^(ζ/10)) := by
  have hv : 0 < ζ/10 := by positivity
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

end Cerny.Effective.Model

