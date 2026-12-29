module

public import Cerny.RecordsMarkPairs
public import Cerny.RecordsWeightInput

/-! # G. Exponents for insertion and sequential readings. -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Short

universe u v

variable {n i B T : ℕ} {ι : Type u} {σ : Type v} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {L R : Draw ι} {b : List ι} {ε : ℝ}


open Real Filter
open scoped Topology

variable {a r s g t z ξ : ℝ}

theorem rpow_factor {N M a b : ℝ} (hn : 0 < N) (h : M ≤ N^(b-a)) :
    M * N^a ≤ N^b := by
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N^a)).trans_eq ?_
  rw [← rpow_add hn,sub_add_cancel]

theorem stage_lower {a : ℝ} (ha : 2 ≤ (n:ℝ)^a) :
    (n:ℝ)^a ≤ 2 * powerBudget n a := by
  have h : (n:ℝ)^a < powerBudget n a + (1:ℝ) := Nat.lt_floor_add_one _
  linarith only [ha,h]

theorem log_eventual (S : Sequence.{u}) (ha : 0 < a) :
    ∀ᶠ i in atTop, 64 * (log (S.n i) + 1) < (S.n i:ℝ)^a := by
  have hlog := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp S.size_tendsto
  filter_upwards [hlog.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/128)),
    Pulse.eventually_power S ha 128] with i hh hm
  have hl : log (S.n i) / (S.n i:ℝ)^a < 1/128 := hh
  rw [div_lt_iff₀ (rpow_pos_of_pos (S.real_size_pos i) a)] at hl
  linarith only [hl,hm]

theorem stages (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (hn : 1 ≤ (n:ℝ)) (ha : 0 < a)
    (hl : 64 * (log n + 1) < (n:ℝ)^a) :
    Stable A Y (powerBudget n (2+3*a)) ((n:ℝ)^(-a)) := by
  let i := powerBudget n (1+3*a)
  have h0 := zero_lt_one.trans_le hn
  have hi : i*n ≤ powerBudget n (2+3*a) := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_right (powerBudget_le _) h0.le).trans_eq
    rw [← rpow_add_one h0.ne', show 1+3*a+1 = 2+3*a by ring]
  have hg := log_nonneg hn
  have hx : (n:ℝ)^a ≤ (n:ℝ)^(1+3*a) :=
    rpow_le_rpow_of_exponent_le hn (by linarith only [ha])
  have h2 := stage_lower (show 2 ≤ (n:ℝ)^(1+3*a) by linarith only [hx,hg,hl])
  have hy := mul_le_mul_of_nonneg_right h2 (sq_nonneg ((n:ℝ)^(-a)))
  have he : (n:ℝ)^(1+3*a) * ((n:ℝ)^(-a))^2 = (n:ℝ)^a * n := by
    rw [← rpow_mul_natCast h0.le, ← rpow_add h0, Nat.cast_ofNat,
      show 1+3*a + -a*2 = a+1 by ring, rpow_add_one h0.ne']
  rw [he] at hy
  refine insertion A Y hn (by positivity)
    (rpow_le_one_of_one_le_of_nonpos hn (by linarith only [ha])) hi ?_
  dsimp [i]
  linarith only [mul_lt_mul_of_pos_right hl h0, hy, mul_pos h0 (show 0 < log n + 1 by linarith)]

theorem trials (hn : 1 ≤ (n:ℝ)) (ha : 0 < a)
    (hl : 64 * (log n + 1) < (n:ℝ)^(r-a)) :
    0 < powerBudget n r ∧
      32 * log n / (powerBudget n r:ℝ) ≤ (n:ℝ)^(-a) := by
  have h0 := zero_lt_one.trans_le hn
  have hg := log_nonneg hn
  have hx : (n:ℝ)^(r-a) ≤ (n:ℝ)^r :=
    rpow_le_rpow_of_exponent_le hn (by linarith only [ha])
  have h2 := stage_lower (show 2 ≤ (n:ℝ)^r by linarith only [hx,hg,hl])
  have hj : 0 < (powerBudget n r:ℝ) := by linarith only [hx,hg,hl,h2]
  refine ⟨Nat.cast_pos.mp hj, (div_le_iff₀ hj).mpr ?_⟩
  have h3 := mul_le_mul_of_nonneg_left h2 (rpow_nonneg h0.le (-a))
  rw [← rpow_add h0, show -a+r = r-a by ring] at h3
  linarith only [hl,h3]

end Cerny.Marker

