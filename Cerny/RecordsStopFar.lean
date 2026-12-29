module

public import Cerny.RecordsStopGain
public import Cerny.PhaseRowanReadout

/-!
# Stopped product. Wrong terminal readings of the real row

All prefixes are allowed, at their actual lengths. The excess slope
and error may be enlarged to common values with the floor estimate.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {k C : ℕ} {b p₀ p₁ ε : ℝ} {u : List ι}

def radius (k : ℕ) := 1 / (8 * (k : ℝ))

theorem radius_pos (hk : 1 ≤ k) : 0 < radius k := by
  have ht : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  unfold radius
  positivity

theorem radius_le (hk : 1 ≤ k) : radius k ≤ 1 := by
  have ht : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : (1 : ℝ) ≤ 8 * k := by linarith only [ht]
  exact (div_le_one (zero_lt_one.trans_le hu)).mpr hu

theorem far_cost (A : DFA ι (Fin n)) (T : Finset (Fin n)) (p : Fin n → ℝ)
    (b : ℝ) (hk : 1 ≤ k) (v : List ι) :
    radius k * far A T p b k v ≤
      ∑ y ∈ T, deviation (radius k) (A.pushRow v (b⁻¹ • p) y) := by
  unfold far
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
    (fun y => 1 / (4 * (k : ℝ)) ≤ |A.pushRow v p y / b - 1|) T)
    (fun _ _ _ => deviation_nonneg _ _))
  apply Finset.sum_le_sum
  intro y hy
  have ht := (Finset.mem_filter.mp hy).2
  rw [map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  apply le_trans _ (le_max_left _ _)
  have he : 1 / (4 * (k : ℝ)) = 2 * radius k := by
    have ht' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    unfold radius
    field_simp
    norm_num
  rw [he] at ht
  linarith only [ht]

theorem Minimizes.tested (hk : 1 ≤ k)
    (z : Minimizes A (radius k) p₀ (b⁻¹ • row A Y G) u)
    (hY : Y.Nonempty) (hm : Mixer A G.law G.word ρ) (hb : 0 < b)
    (hcost : ∀ i, (G.word i).length ≤ B) (hp : 0 ≤ p₀)
    (ht : ∀ y ∈ T, |A.pushRow u (b⁻¹ • row A Y G) y - 1| ≤ radius k)
    (hs : ∀ j, (F.word j).length + B ≤ C)
    (hprice : p₀ ≤ p₁) (hε : b⁻¹ * Y.card * ρ ≤ ε) (he : 0 ≤ ε) (v : List ι) :
    G.law.mean (fun i => far A T (row A Y (G.append F)) b k (v ++ G.word i ++ u)) ≤
      32 * k * (p₁ * (v.length + (C : ℝ)) + ε) := by
  apply le_of_mul_le_mul_left _ (radius_pos hk)
  have hr := G.law.mean_mono (fun i =>
    far_cost A T (row A Y (G.append F)) b hk (v ++ G.word i ++ u))
  rw [FiniteLaw.mul_mean] at hr
  apply (hr.trans (z.with_suffix hY hm (inv_pos.mpr hb) hcost hp ht hs v)).trans
  have heq : radius k * (32 * (k : ℝ)) = 4 := by
    have ht' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    unfold radius
    field_simp
    ring
  rw [← mul_assoc (radius k), heq]
  linarith only [he, hε, mul_le_mul_of_nonneg_right hprice
    (show 0 ≤ (v.length : ℝ) + C by positivity)]

end Cerny.Rowan
