module

public import Cerny.CorrectionProcess
public import Cerny.CorrectionMask

/-!
# S2(9) and (12). Endpoint comparison for clipped real coordinates

Static clipping can only reduce distance to j times the membership
indicator. Its lost total mass is also bounded by the same discrepancy,
so the total linear part of the potential costs only endpoint error.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse.Band

open Finset

variable {σ Ω : Type*} [Fintype σ] [Fintype Ω] {j : ℕ}

theorem clip_target (j : ℕ) (x : ℝ) (P : Prop) :
    |min x (j : ℝ) - j * flag P| ≤ |x - j * flag P| := by
  have h : (j : ℝ) * flag P ≤ j := by
    simpa using mul_le_mul_of_nonneg_left (flag_le_one P) (Nat.cast_nonneg (α := ℝ) j)
  simpa only [min_eq_left h] using min_contract x (j * flag P) j

theorem clip_excess (j : ℕ) (x : ℝ) (P : Prop) :
    x - min x (j : ℝ) ≤ |x - j * flag P| := by
  have h : (j : ℝ) * flag P ≤ j := by
    simpa using mul_le_mul_of_nonneg_left (flag_le_one P) (Nat.cast_nonneg (α := ℝ) j)
  rcases le_total x (j : ℝ) with hx | hx
  · rw [min_eq_left hx, sub_self]
    exact abs_nonneg _
  · rw [min_eq_right hx]
    exact (sub_le_sub le_rfl h).trans (le_abs_self _)

theorem product_left {x y : ℝ} (hj : 1 ≤ (j : ℝ)) (hy : 0 ≤ y) :
    1 ≤ min x (j : ℝ) * min y j + j * |x - 1| + j * |y - 1| := by
  have h (z : ℝ) : 1 - min z (j : ℝ) ≤ |z - 1| := by
    simpa only [min_eq_left hj, abs_sub_comm z 1] using
      (le_abs_self _).trans (min_contract 1 z j)
  have hx' := mul_le_mul (h x) (min_le_right y (j : ℝ))
    (le_min hy (Nat.cast_nonneg _)) (abs_nonneg _)
  have hy' := mul_le_mul_of_nonneg_right hj (abs_nonneg (y-1))
  linarith only [hx', h y, hy']

theorem product_right {x y : ℝ} (j : ℕ) (P Q : Prop) (hy : 0 ≤ y) :
    min x (j : ℝ) * min y j ≤ (j : ℝ)^2 * flag (P ∧ Q) +
      j * |x - j * flag P| + j * |y - j * flag Q| := by
  have h (z : ℝ) (R : Prop) : min z (j : ℝ) - j * flag R ≤ |z - j * flag R| :=
    (le_abs_self _).trans (clip_target j z R)
  have hP : (j : ℝ) * flag P ≤ j := by
    simpa using mul_le_mul_of_nonneg_left (flag_le_one P) (Nat.cast_nonneg (α := ℝ) j)
  have hx' := mul_le_mul (h x P) (min_le_right y (j : ℝ))
    (le_min hy (Nat.cast_nonneg _)) (abs_nonneg _)
  have hy' := mul_le_mul (h y Q) hP
    (mul_nonneg (Nat.cast_nonneg _) (flag_nonneg P)) (abs_nonneg _)
  have he : flag (P ∧ Q) = flag P * flag Q := by
    by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]
  rw [he]
  linarith only [hx', hy']

variable {θ : ℝ} (t : FiniteLaw Ω) (X : σ → ℝ) (Y : Ω → σ → ℝ)
    (T : Ω → Finset σ)

def err (j : ℕ) (x : σ) := t.mean (fun i => |Y i x - j * flag (x ∈ T i)|)

def credit (j : ℕ) (θ b : ℝ) (x : σ) :=
  t.mean (fun i => F j θ (min (Y i x) j)) - F j θ (min (X x) j) + b

omit [Fintype σ] in
theorem product_mean (j : ℕ) (hy : ∀ i x, 0 ≤ Y i x) (x y : σ) :
    t.mean (fun i => min (Y i x) (j : ℝ) * min (Y i y) j) ≤ (j : ℝ)^2 * joint t T x y +
      j * err t Y T j x + j * err t Y T j y := by
  have h := t.mean_mono fun i => product_right (x := Y i x) j (x ∈ T i) (y ∈ T i) (hy i y)
  simp only [t.mean_add, t.mul_mean] at h
  exact h

omit [Fintype σ] in
theorem credit_single {b : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hx : ∀ x, 0 ≤ X x) (hy : ∀ i x, 0 ≤ Y i x) (x : σ) :
    credit t X Y j θ b x ≤ 8 * (j+1 : ℝ)^2 * θ +
      6 * (j+1 : ℝ) * (X x - t.mean (fun i => Y i x) + err t Y T j x) + b := by
  have hf (z : ℝ) (hz : 0 ≤ z) := F_linear (j := j) hθ hθ'
    (le_min hz (Nat.cast_nonneg _)) (min_le_right z j)
  have h₁ := (abs_le.mp (hf (X x) (hx x))).1
  have h₂ := t.mean_le fun i => (abs_le.mp (hf (Y i x) (hy i x))).2
  rw [t.mean_add, t.mul_mean] at h₂
  have h₃ : t.mean (fun i => Y i x) - t.mean (fun i => min (Y i x) j) ≤ err t Y T j x := by
    rw [← t.mean_sub]
    exact t.mean_mono fun i => clip_excess j _ _
  have h₄ := (min_le_left (X x) (j : ℝ))
  have hp : 0 ≤ 6 * (j+1 : ℝ) := by positivity
  unfold credit
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h₃ hp, mul_le_mul_of_nonneg_left h₄ hp]

theorem credit_sum {b : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hx : ∀ x, 0 ≤ X x) (hy : ∀ i x, 0 ≤ Y i x)
    (h : ∀ i, ∑ x, Y i x = ∑ x, X x) :
    ∑ x, credit t X Y j θ b x ≤ Fintype.card σ * (8 * (j+1 : ℝ)^2 * θ + b) +
      6 * (j+1 : ℝ) * (∑ x, err t Y T j x) := by
  have hm : ∑ x, t.mean (fun i => Y i x) = ∑ x, X x := by
    rw [← t.mean_sum univ (fun x i => Y i x)]
    simp only [h, t.mean_const]
  apply (sum_le_sum (s := univ) fun x _ =>
    credit_single t X Y T (b := b) (j := j) hθ hθ' hx hy x).trans
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    sum_sub_distrib, hm, sub_self, zero_add]
  exact le_of_eq (by ring)

end Cerny.Sparse.Band
