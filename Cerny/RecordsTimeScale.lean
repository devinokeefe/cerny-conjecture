module

public import Cerny.RecordsMargins
public import Cerny.Rates

/-!
# S2. Uniform bounds for logarithmic access time

Both the normalized access time and the number of repetitions are
subpower. This remains true after multiplication by fixed constants.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Stat

universe u

def steps (n : ℕ) : ℕ := Nat.clog 2 n + 1

variable {S : Sequence.{u}} {α δ x h : ℝ} {F : Family S α δ x}

theorem steps_subpower (S : Sequence.{u}) :
    Subpower S.n (fun i => (steps (S.n i) : ℝ)) := by
  intro ε hε
  filter_upwards [S.grows.eventually (Scale.eventually_route_short hε),
    S.grows.eventually (eventually_gt_atTop 1)] with i hi hn
  have h1 := Nat.clog_pos (by decide : 1 < 2) hn
  have h2 : steps (S.n i) * (S.n i)^2 ≤ powerBudget (S.n i) (2 + ε) := by
    apply le_trans _ hi
    apply Nat.mul_le_mul_right
    unfold steps
    omega
  have he : (steps (S.n i) : ℝ) * (S.n i : ℝ)^2 ≤ (S.n i : ℝ)^(2 + ε) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
  rw [Real.rpow_add (S.real_size_pos i), Real.rpow_two, mul_comm _ (_ ^ ε)] at he
  rw [abs_of_nonneg (by positivity)]
  exact le_of_mul_le_mul_right he (pow_pos (S.real_size_pos i) 2)

theorem Family.Physical.relative_cost (z : F.Physical h) :
    Subpower S.n (fun i => ((F.chart i).b : ℝ) / (S.n i : ℝ)^2) := by
  intro ε hε
  filter_upwards [z.short ε hε] with i hi
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (pow_pos (S.real_size_pos i) 2), mul_comm,
    ← Real.rpow_two, ← Real.rpow_add (S.real_size_pos i)]
  exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))

def Family.duration (F : Family S α δ x) (i : ℕ) : ℝ :=
  (steps (S.n i) : ℝ) * ((F.chart i).b : ℝ) / (S.n i : ℝ)^2

theorem Family.Physical.scaled (z : F.Physical h) (R : ℝ) :
    Subpower S.n (fun i => R * F.duration i) := by
  have hR : Subpower S.n (fun _ => R) :=
    fun _ hε => ((tendsto_rpow_atTop hε).comp S.size_tendsto).eventually (eventually_ge_atTop |R|)
  simpa only [Family.duration, mul_div_assoc] using
    hR.mul ((steps_subpower S).mul z.relative_cost S.grows) S.grows

theorem Family.Physical.envelope (z : F.Physical h) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, R * F.duration i * (S.n i : ℝ)^2 ≤ powerBudget (S.n i) (2 + η) := by
  filter_upwards [z.scaled (2 * R) η hη] with i hi
  have hn := S.real_size_pos i
  have hh := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hi) (sq_nonneg (S.n i : ℝ))
  have he : (S.n i : ℝ)^η * (S.n i : ℝ)^2 = (S.n i : ℝ)^(2 + η) := by
    rw [Real.rpow_add hn, Real.rpow_two, mul_comm]
  rw [he] at hh
  have hf : 1 ≤ powerBudget (S.n i) (2 + η) := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow (S.real_size_one i) (by positivity)
  have h1 : (1 : ℝ) ≤ powerBudget (S.n i) (2 + η) := by exact_mod_cast hf
  have ht : (S.n i : ℝ)^(2 + η) < (powerBudget (S.n i) (2 + η) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith only [hh, ht, h1]

theorem Family.Physical.normalized (z : F.Physical h) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun i => R * F.duration i / S.n i) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => 1 / (S.n i : ℝ)^(1/2:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      S.size_tendsto)
  refine squeeze_zero' (Eventually.of_forall fun i => by unfold Family.duration; positivity) ?_ hlim
  filter_upwards [z.scaled R (1/2) (by norm_num)] with i hi
  have hn := S.real_size_pos i
  apply (div_le_div_of_nonneg_right ((le_abs_self _).trans hi) hn.le).trans_eq
  rw [div_eq_div_iff (by positivity) (by positivity), ← Real.rpow_add hn]
  norm_num

end Cerny.Stat
