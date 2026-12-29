module

public import Cerny.RecordsStopFinite

/-!
# Low ordered count. Passing from powers to the finite margins
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

open Filter
open scoped Topology

variable {S : Sequence.{u}} {σ γ r : ℝ}

theorem eventual_scale (S : Sequence.{u}) (hs : 0 < σ) (hm : σ ≤ 1/50) :
    ∀ᶠ i in atTop, Scale (S.n i) ((S.n i:ℝ)^σ) := by
  have ht := (tendsto_rpow_atTop hs).comp S.size_tendsto
  have hlog : Tendsto (fun i => Real.log (S.n i) / (S.n i:ℝ)^σ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero.comp S.size_tendsto
  filter_upwards [ht.eventually (eventually_ge_atTop 1000),
    S.size_tendsto.eventually (eventually_ge_atTop 2),
    hlog.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with i hi hn hl
  have hp := S.real_size_pos i
  refine ⟨hi,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hp.le]
    have ha := Real.rpow_le_rpow_of_exponent_le (S.real_size_one i)
      (by norm_num; linarith only [hm] : σ * ((50:ℕ):ℝ) ≤ 1)
    rwa [Real.rpow_one] at ha
  apply le_trans (Real.log_le_log (by positivity)
    (show (S.n i:ℝ)+1 ≤ (S.n i:ℝ)^2 by nlinarith only [hn]))
  rw [Real.log_pow,Nat.cast_ofNat]
  linarith only [(div_lt_iff₀ (by positivity : 0 < (S.n i:ℝ)^σ)).mp hl]

theorem power_margin (hn : 1 ≤ (n:ℝ)) (hs : 40*σ ≤ γ) :
    (n:ℝ)^(1-γ) ≤ n/((n:ℝ)^σ)^40 := by
  have hp := zero_lt_one.trans_le hn
  rw [← Real.rpow_mul_natCast hp.le]
  have ha := Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num; linarith only [hs] : 1-γ ≤ 1-σ*((40:ℕ):ℝ))
  rwa [Real.rpow_sub hp 1 (σ*((40:ℕ):ℝ)),Real.rpow_one] at ha

theorem Scale.dense {x : ℝ} (s : Scale n r) (hx : 0 < x) (hr : 4/x ≤ r)
    (hy : 3*x/4 < (A.rank b:ℝ)/n) :
    x/2 * n + n/r^40 ≤ (A.rank b:ℝ) := by
  have hp := s.rp
  have hn := s.np
  have h' := hr.trans (show r ≤ r^40 from le_self_pow₀ s.r1 (by decide))
  rw [div_le_iff₀ hx] at h'
  have hh : (n:ℝ)/r^40 ≤ x/4 * n := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h' hn.le]
  linarith only [hh,(lt_div_iff₀ hn).mp hy]

end Cerny.Short
