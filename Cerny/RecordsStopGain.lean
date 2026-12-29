module

public import Cerny.RecordsStopOptimize
public import Cerny.RecordsStopDrift
public import Cerny.RecordsStopCoin

/-!
# Stopped product. Retained stationary readings

The inequality holds for every fixed prefix. Jensen on the discarded
labels charges only their total drift. A second Jensen step permits
the short independent suffix used to construct the positive floor.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {a δ p₀ : ℝ} {u : List ι}

theorem retained_mean {Ω : Type*} [Fintype Ω] (q : FiniteLaw Ω)
    (T : Finset (Fin n)) (m : Fin n → ℝ) (Z : Ω → Fin n → ℝ) {L E : ℝ}
    (ht : ∀ y ∈ T, |m y - 1| ≤ δ)
    (hd : ∑ x, |(q.mean fun i => Z i x) - m x| ≤ E)
    (hg : ∀ i, (∑ x, deviation δ (Z i x)) ≤ (∑ x, deviation δ (m x)) + L) :
    q.mean (fun i => ∑ x ∈ T, deviation δ (Z i x)) ≤ L + E := by
  let R (x : Fin n) := q.mean fun i => deviation δ (Z i x)
  have hs (x : Fin n) : (if x ∈ T then R x else 0) + deviation δ (m x) ≤
      R x + |(q.mean fun i => Z i x) - m x| := by
    by_cases hx : x ∈ T
    · have hz : deviation δ (m x) = 0 := max_eq_right (sub_nonpos.mpr (ht x hx))
      rw [ite_eq_left hx, hz, add_zero]
      exact le_add_of_nonneg_right (abs_nonneg _)
    rw [ite_eq_right hx, zero_add, abs_sub_comm]
    exact (deviation_lipschitz _ _ _).trans (add_le_add (deviation_mean q _ _) le_rfl)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hs x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at hh
  have hc := q.mean_le hg
  rw [q.mean_sum Finset.univ (fun x i => deviation δ (Z i x))] at hc
  rw [q.mean_sum T (fun x i => deviation δ (Z i x))]
  unfold R at hh
  linarith only [hh, hc, hd]

theorem Minimizes.retained (z : Minimizes A δ p₀ (a • row A Y G) u)
    (hY : Y.Nonempty) (hm : Mixer A G.law G.word ρ) (ha : 0 < a)
    (hcost : ∀ i, (G.word i).length ≤ B) (hp : 0 ≤ p₀)
    (ht : ∀ y ∈ T, |A.pushRow u (a • row A Y G) y - 1| ≤ δ)
    (v : List ι) :
    G.law.mean (fun i => ∑ x ∈ T,
      deviation δ (A.pushRow (v ++ G.word i ++ u) (a • row A Y G) x)) ≤
      4 * (p₀ * (v.length + (B : ℝ))) + a * Y.card * ρ := by
  apply retained_mean G.law T _ (fun i => A.pushRow (v ++ G.word i ++ u) (a • row A Y G))
    ht (drift_suffix hY hm ha v u)
  intro i
  apply (z.gain (v ++ G.word i)).trans
  rw [List.length_append, Nat.cast_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Nat.cast_le.mpr (hcost i))) hp) (by norm_num))

theorem suffix_mean (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G F : Draw ι) (a δ : ℝ)
    (T : Finset (Fin n)) (w : List ι) :
    (∑ x ∈ T, deviation δ (A.pushRow w (a • row A Y (G.append F)) x)) ≤
      F.law.mean (fun j => ∑ x ∈ T,
        deviation δ (A.pushRow (F.word j ++ w) (a • row A Y G) x)) := by
  rw [F.law.mean_sum T (fun x j =>
    deviation δ (A.pushRow (F.word j ++ w) (a • row A Y G) x))]
  apply Finset.sum_le_sum
  intro x _
  apply le_trans _ (deviation_mean F.law _ _)
  have he : a • row A Y (G.append F) =
      fun y => F.law.mean (fun j => A.pushRow (F.word j) (a • row A Y G) y) := by
    funext y
    simp only [row_append, map_smul, Pi.smul_apply, smul_eq_mul, FiniteLaw.mul_mean]
  rw [he, Scale.push_mean]
  simp only [← DFA.pushRow_append, le_refl]

theorem Minimizes.with_suffix {C : ℕ}
    (z : Minimizes A δ p₀ (a • row A Y G) u)
    (hY : Y.Nonempty) (hm : Mixer A G.law G.word ρ) (ha : 0 < a)
    (hcost : ∀ i, (G.word i).length ≤ B) (hp : 0 ≤ p₀)
    (ht : ∀ y ∈ T, |A.pushRow u (a • row A Y G) y - 1| ≤ δ)
    (hs : ∀ j, (F.word j).length + B ≤ C) (v : List ι) :
    G.law.mean (fun i => ∑ x ∈ T,
      deviation δ (A.pushRow (v ++ G.word i ++ u) (a • row A Y (G.append F)) x)) ≤
      4 * (p₀ * (v.length + (C : ℝ))) + a * Y.card * ρ := by
  apply (G.law.mean_mono (fun i => suffix_mean A Y G F a δ T (v ++ G.word i ++ u))).trans
  rw [G.law.mean_comm F.law]
  apply F.law.mean_le
  intro j
  simp only [← List.append_assoc]
  apply (z.retained hY hm ha hcost hp ht (F.word j ++ v)).trans
  have hle : (((F.word j).length : ℝ) + v.length + B) ≤ v.length + (C : ℝ) := by
    have hh : ((F.word j).length : ℝ) + B ≤ C := by exact_mod_cast hs j
    linarith only [hh]
  rw [List.length_append, Nat.cast_add]
  gcongr

end Cerny.Rowan
