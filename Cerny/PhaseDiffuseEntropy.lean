module

public import Cerny.PhaseDiffuseMass
public import Cerny.ChartEntropy

/-!
# G4. Entropy gain on an unnormalized matrix

A zero matrix and a sparse collection of terminal cells are allowed.
Every update is a half mixture with a permutation conjugate.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset
open Real (log log_nonpos log_inv)

variable {n : ℕ}

def ent (M : Fin n → Fin n → ℝ) := ∑ x, ∑ y, -M x y * log (M x y)
def dist (M L : Fin n → Fin n → ℝ) := ∑ x, ∑ y, |M x y - L x y|
def twist (M : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
  fun x y => M (π x) (π y)
def update (M : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
  fun x y => (M x y + M (π x) (π y)) / 2

theorem ent_nonneg {M : Fin n → Fin n → ℝ} (hm : ∀ x y, 0 ≤ M x y)
    (hu : ∀ x y, M x y ≤ 1) : 0 ≤ ent M :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hm x y)) (log_nonpos (hm x y) (hu x y))

theorem ent_upper {M : Fin n → Fin n → ℝ} (hn : 0 < (n : ℝ)) (hm : ∀ x y, 0 ≤ M x y) :
    ent M ≤ mass M * log n + n := by
  have he (x y : Fin n) : -M x y * log (M x y) ≤ M x y * log n + (n:ℝ)⁻¹ := by
    have h := FiniteLaw.abs_log_test (hm x y) (inv_pos.mpr hn).le
      (fun _ => inv_pos.mpr hn) 0
    rw [log_inv] at h
    linarith only [h, hm x y]
  apply (sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => he x y).trans_eq
  simp only [sum_add_distrib, ← sum_mul, mass, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ hn.ne', mul_one]

theorem scalar_gain {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℝ) :
    -x * log x + -y * log y + a * |x-y| ≤
      2 * (-( (x+y)/2 ) * log ((x+y)/2)) + a^2 * (x+y) := by
  have hm : 0 ≤ (x+y)/2 := by positivity
  have h₁ := FiniteLaw.abs_log_test hx hm (fun h => by positivity) a
  have h₂ := FiniteLaw.abs_log_test hy hm (fun h => by positivity) a
  rw [show x - (x+y)/2 = (x-y)/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₁
  rw [show y - (x+y)/2 = (y-x)/2 by ring, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2), abs_sub_comm y x] at h₂
  linarith only [h₁, h₂]

theorem sum_twist (π : Equiv.Perm (Fin n)) (g : Fin n → Fin n → ℝ) :
    ∑ x, ∑ y, g (π x) (π y) = ∑ x, ∑ y, g x y := by
  simp_rw [Equiv.sum_comp π (g _)]
  exact Equiv.sum_comp π (fun x => ∑ y, g x y)

theorem mass_update (M : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    mass (update M π) = mass M := by
  unfold mass update
  simp only [← sum_div, sum_add_distrib, sum_twist]
  ring

theorem ent_gain {M : Fin n → Fin n → ℝ} (hm : ∀ x y, 0 ≤ M x y)
    (π : Equiv.Perm (Fin n)) (a : ℝ) :
    2 * ent M + a * dist M (twist M π) ≤ 2 * ent (update M π) + 2 * a^2 * mass M := by
  have h := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ =>
    scalar_gain (hm x y) (hm (π x) (π y)) a))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_twist π (fun x y => -M x y * log (M x y)), sum_twist π M] at h
  unfold dist ent twist update mass
  linarith only [h]

end Cerny.Diffuse
