module

public import Cerny.RecordsStopRoute
public import Cerny.CorrectionTV
public import Cerny.RecordsDrift

/-!
# Rowan (1). Excess above the price ratio

The ordinary raw count row pays exactly for the loss of rank. The
mixer comparison transfers the estimate to a row started on Y at
either normalization needed for the stopped product.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {R : Finset (Fin n)} {a b p₀ : ℝ}

theorem excess_counts (A : DFA ι (Fin n)) (R : Finset (Fin n))
    (v : List ι) (hb : 0 ≤ b) :
    (∑ x, max (b * counts A R v x - b) 0) =
      b * ((R.card : ℝ) - (A.act R v).card) := by
  have he (x : Fin n) : max (b * counts A R v x - b) 0 =
      b * (counts A R v x - setRow (A.act R v) x) := by
    by_cases hx : x ∈ A.act R v
    · rw [setRow, ite_eq_left hx, mul_sub, mul_one,
        max_eq_left (sub_nonneg.mpr (le_mul_of_one_le_right hb (one_le_counts hx)))]
    · rw [counts_zero_outside hx, setRow, ite_eq_right hx, mul_zero, zero_sub,
        max_eq_right (neg_nonpos.mpr hb), sub_self, mul_zero]
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, counts_total, sum_setRow]

theorem excess_shift (A : DFA ι (Fin n)) {G : Draw ι} {B : ℕ}
    (hcost : ∀ i, (G.word i).length ≤ B) (hb : 0 ≤ b) (hp : 0 ≤ p₀)
    (hprice : ∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤ p₀ * v.length)
    (v : List ι) :
    (∑ x, max (A.pushRow v (b • row A R G) x - b) 0) ≤
      b * p₀ * (v.length + (B : ℝ)) := by
  have hmean (x : Fin n) : max (A.pushRow v (b • row A R G) x - b) 0 ≤
      G.law.mean (fun i => max (b * counts A R (G.word i ++ v) x - b) 0) := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, row, push_meanCounts, meanCounts]
    apply max_le _ (G.law.mean_nonneg fun _ => le_max_right _ _)
    have hh := G.law.mean_mono (fun i => le_max_left (b * counts A R (G.word i ++ v) x - b) 0)
    rwa [FiniteLaw.mean_sub, FiniteLaw.mean_const, FiniteLaw.mul_mean] at hh
  apply (Finset.sum_le_sum (fun x _ => hmean x)).trans
  rw [← G.law.mean_sum Finset.univ
    (fun x i => max (b * counts A R (G.word i ++ v) x - b) 0)]
  apply G.law.mean_le
  intro i
  rw [excess_counts A R _ hb, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  apply (hprice _).trans
  apply mul_le_mul_of_nonneg_left _ hp
  rw [List.length_append, Nat.cast_add, add_comm]
  exact add_le_add le_rfl (Nat.cast_le.mpr (hcost _))

theorem compare_rows (hY : Y.Nonempty) (hR : R.Nonempty) (hm : Mixer A G.law G.word ρ)
    (ha : 0 ≤ a) (he : a * Y.card = b * R.card) :
    massAbs (a • row A Y G - b • row A R G) ≤ a * Y.card * ρ := by
  have ht := hm.inputs (FiniteLaw.uniformOn Y hY) (FiniteLaw.uniformOn R hR)
  have hn := mul_nonneg ha (Nat.cast_nonneg (α := ℝ) Y.card)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hn)
  rw [massAbs, FiniteLaw.lone, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, row, row,
    meanCounts_eq A hY, meanCounts_eq A hR, ← mul_assoc, ← mul_assoc, ← he, ← mul_sub,
    abs_mul, abs_of_nonneg hn]

theorem excess_scaled (hY : Y.Nonempty) (hR : R.Nonempty) (hm : Mixer A G.law G.word ρ)
    (hcost : ∀ i, (G.word i).length ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a * Y.card = b * R.card) (hp : 0 ≤ p₀)
    (hprice : ∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤ p₀ * v.length) :
    Excess A (a • row A Y G) B b (b * p₀) (a * Y.card * ρ) := by
  intro v
  let r := a • row A Y G
  let s := b • row A R G
  have hc := (Scale.push_lone A v r s).trans (compare_rows hY hR hm ha he)
  apply le_trans _ (add_le_add (excess_shift A hcost hb hp hprice v) hc)
  rw [massAbs, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [Pi.sub_apply]
  apply max_le
  · change A.pushRow v r x - b ≤ max (A.pushRow v s x - b) 0 + _
    linarith only [le_max_left (A.pushRow v s x - b) 0,
      le_abs_self (A.pushRow v r x - A.pushRow v s x)]
  · exact add_nonneg (le_max_right _ _) (abs_nonneg _)

end Cerny.Rowan
