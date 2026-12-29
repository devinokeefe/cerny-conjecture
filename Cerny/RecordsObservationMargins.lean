module

public import Cerny.RecordsTimeScale

/-!
# S2. Scalar bounds for observation and repair

The repair count and all the physical lengths have a single subpower
envelope after normalization. The loss on each mixer copy is smaller
by a fixed power, which absorbs every logarithmic repetition count.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Stat

universe u

variable {S : Sequence.{u}} {α δ x h P τ η : ℝ} {F : Family S α δ x}

theorem cost_bounds {b L n : ℝ} (hn : 0 < n) (hb : n^2 ≤ b) (hL : b ≤ L)
    (hP : 1 ≤ P) (hτ : 0 < τ) :
    let C := L + 3 * b
    let K := (1 + P / n^2 * C) / τ
    let K₀ := (1 + 4 * P) / τ
    0 ≤ K ∧ K ≤ K₀ * (L / n^2) ∧
      L + 2 * K * n^2 + C + b ≤ (6 + 2 * K₀) * (L / n^2) * n^2 := by
  intro C K K₀
  have hp : 0 < P := by linarith
  have hb' : 0 < b := (sq_pos_of_pos hn).trans_le hb
  have hL' := hb'.trans_le hL
  have hc : C ≤ 4 * L := by unfold C; linarith only [hL]
  have h1 : (1:ℝ) ≤ L / n^2 := (one_le_div (by positivity)).mpr (hb.trans hL)
  have hk : K ≤ K₀ * (L / n^2) := by
    unfold K K₀
    rw [div_mul_eq_mul_div (1 + 4 * P), div_le_div_iff_of_pos_right hτ]
    apply (add_le_add h1 (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ P / n^2))).trans_eq
    ring
  refine ⟨by unfold K C; positivity, hk, ?_⟩
  have hcanc : L / n^2 * n^2 = L := div_mul_cancel₀ L (by positivity)
  have hkm := mul_le_mul_of_nonneg_right hk (sq_nonneg n)
  linarith only [hL, hc, hkm, hcanc]

theorem Family.repetitions (F : Family S α δ x) :
    ∀ᶠ i in atTop, steps (S.n i) * (F.chart i).d₀ ≤ (F.chart i).d := by
  filter_upwards [steps_subpower S δ F.room] with i hi
  have hn := S.real_size_pos i
  have hh := (le_abs_self _).trans hi
  have hw := (F.chart i).f.relative
  rw [Real.rpow_neg hn.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hn _)] at hw
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  apply le_trans _ hw
  have h₀ := Nat.cast_nonneg (α := ℝ) (F.chart i).d₀
  rw [mul_comm (10 * _)]
  exact mul_le_mul hh (by linarith only [h₀]) h₀ (by positivity)

theorem Family.floor_margin (F : Family S α δ x) (hτ : 0 < τ) (K₀ : ℕ) :
    ∀ᶠ i in atTop, (2 : ℝ)^K₀ * (8 * (F.chart i).d₀) ≤
      ((S.A i).rank (F.chart i).B : ℝ) * τ := by
  have hl := (F.early.const_mul 8).const_mul ((2 : ℝ)^K₀)
  have hr := F.density.mul_const τ
  simp only [mul_zero] at hl
  filter_upwards [hl.eventually_lt hr (mul_pos F.positive hτ)] with i hi
  rw [← div_le_div_iff_of_pos_right (S.real_size_pos i)]
  convert hi.le using 1 <;> ring

theorem Family.Physical.observe_margins (z : F.Physical h)
    (hP : 1 ≤ P) (hτ : 0 < τ) (hη : 0 < η) (K₀ : ℕ) :
    ∀ᶠ i in atTop, ∃ ℓ : ℕ, (F.chart i).Margins P τ η K₀ ℓ := by
  let R := (1 + 4 * P) / τ
  have hp : 0 < P := by linarith
  have hR : 0 ≤ R := by unfold R; positivity
  have hs := (z.normalized hR).add F.loss
  rw [add_zero] at hs
  have he := z.envelope (6 + 2 * R) (sub_pos.mpr z.power)
  rw [show 2 + (h - 2) = h by ring] at he
  filter_upwards [F.repetitions, F.floor_margin hτ K₀, S.grows.eventually (eventually_gt_atTop 1),
    hs.eventually_lt F.density F.positive, z.envelope (6 + 2 * R) hη, he]
      with i hE hf hn hcut hη' hh
  let n := S.n i
  let w := F.chart i
  let ℓ := Nat.clog 2 n
  let L := (ℓ + 1) * w.b
  let C := (L : ℝ) + 3 * w.b
  let K := (1 + P / (n : ℝ)^2 * C) / τ
  have hn' : (0:ℝ) < n := S.real_size_pos i
  have hb : (n : ℝ)^2 ≤ w.b := by exact_mod_cast w.f.base
  have hl : (w.b : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos ℓ))
  have ht : F.duration i = (L : ℝ) / (n : ℝ)^2 := by
    unfold Family.duration L
    rw [Nat.cast_mul]
    rfl
  obtain ⟨hk, hku, htotal⟩ := cost_bounds hn' hb hl hP hτ
  rw [← ht] at hku htotal
  have hK : K + w.d < (S.A i).rank w.B := by
    rw [← div_lt_div_iff_of_pos_right hn', add_div]
    exact lt_of_le_of_lt (add_le_add (div_le_div_of_nonneg_right hku hn'.le) le_rfl) hcut
  rw [← z.duration i] at hh
  have hfin : (L : ℝ) + 2 * K * (n : ℝ)^2 + C + w.b ≤ w.H := htotal.trans hh
  have hc : 0 ≤ C := by unfold C; positivity
  have hk' : 0 ≤ K := hk
  have hL : L ≤ w.H := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [hfin, hc, Nat.cast_nonneg (α := ℝ) w.b,
      mul_nonneg hk' (sq_nonneg (n : ℝ))]
  refine ⟨ℓ, Nat.le_pow_clog (by decide : 1 < 2) _, Nat.clog_pos (by decide) hn, hf,
    show L ≤ 2 * w.H by omega, hE, hK, ?_, hfin⟩
  exact (le_add_of_nonneg_right (Nat.cast_nonneg w.b)).trans (htotal.trans hη')

end Cerny.Stat
