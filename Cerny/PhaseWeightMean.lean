module

public import Cerny.PhaseWeightFloor
public import Cerny.RatioTwoCost

/-!
# G. Averaging a list of mask tests

A fixed class is charged for missing coverage once, independently of
the list length. Each additional mask incurs only its test cost.
-/

@[expose] public section
noncomputable section

namespace Cerny.Weight

open Finset Stat Diffuse Pulse

universe u

variable {n k T : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z V : Finset (Fin n)} {F G : Draw ι} {u w v B : List ι}
    {p : Fin n → ℝ} {c M E β δ b : ℝ} {x y : Fin n}
    {C : F.Ω × G.Ω → Finset (Fin n)} {cl : Fin n → Fin n}
    {L : Finset (List ι)}

def failure (A : DFA ι (Fin n)) (p : Fin n → ℝ) (c : ℝ)
    (L : Finset (List ι)) (u : List ι)
    (F G : Draw ι) (C : F.Ω × G.Ω → Finset (Fin n)) (x : Fin n) :=
  (F.law.prod G.law).prob fun i => A.evalFrom x (word F G u i) ∉
    RatioTwo.passes A p c L (word F G u i) (C i)

theorem failed_count {H : Finset (Fin n)} (hs : ∀ z ∈ H, (cell A Y w z).card = k)
    (hh : H ⊆ Z) :
    (∑ x ∈ Y, flag (A.evalFrom x w ∉ RatioTwo.passes A p c L w H)) ≤
      (↑(Y.card - k * H.card) : ℝ) + k * ∑ v ∈ L, ((RatioTwo.badAt A p c Z w v).card : ℝ) := by
  let J := RatioTwo.passes A p c L w H
  have ht : (H.card : ℝ) - J.card ≤ ∑ v ∈ L, ((RatioTwo.badAt A p c Z w v).card : ℝ) := by
    have he := RatioTwo.loss_list (A := A) (p := p) (c := c) (w := w) (L := L)
      (D := 0) (Subset.refl H) (by simp)
    simp only [Nat.cast_zero, mul_zero, zero_add] at he
    refine he.trans (sum_le_sum fun v _ => Nat.cast_le.mpr (card_le_card ?_))
    exact filter_subset_filter _ hh
  have he (x) : flag (A.evalFrom x w ∉ J) = 1 - flag (A.evalFrom x w ∈ J) := by
    by_cases hx : A.evalFrom x w ∈ J <;> simp [hx]
  change ∑ x ∈ Y, flag (A.evalFrom x w ∉ J) ≤ _
  simp_rw [he]
  have hs' : ∀ z ∈ J, (cell A Y w z).card = k := fun z hz => hs z (mem_filter.mp hz).1
  have hc : k * H.card ≤ Y.card := by
    rw [← count_cells hs]
    exact card_le_card (filter_subset _ _)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, A.sum_flag_hits, count_cells hs',
    Nat.cast_sub hc, Nat.cast_mul, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)]

theorem total_failure (q : Calibration A Y G X Z u p k c T M E)
    (o : Output A Y u Z k M F G C V cl β δ b)
    (ht : ∀ v ∈ L, v.length + powerBudget n b ≤ T) :
    (∑ x ∈ Y, failure A p c L u F G C x) ≤
      M + (n:ℝ)^(1-δ) + k * ((L.card:ℝ)*E) := by
  let g := fun v i => ((RatioTwo.badAt A p c Z (word F G u i) v).card : ℝ)
  have hg (v : List ι) (hv : v ∈ L) : (F.law.prod G.law).mean (g v) ≤ E := by
    rw [F.law.mean_prod]
    apply F.law.mean_le
    intro i
    have hi : (v ++ F.word i).length ≤ T := by
      rw [List.length_append]
      exact (Nat.add_le_add_left (o.length i) _).trans (ht v hv)
    simpa only [g, RatioTwo.badAt, word, List.append_assoc] using q.test _ hi
  have he := sum_le_sum hg
  rw [sum_const, nsmul_eq_mul] at he
  let d := F.law.prod G.law
  let f := fun x i => flag (A.evalFrom x (word F G u i) ∉
    RatioTwo.passes A p c L (word F G u i) (C i))
  change ∑ x ∈ Y, d.mean (f x) ≤ _
  rw [← d.mean_sum Y f]
  refine le_trans (b := d.mean fun i =>
      (↑(Y.card - k * (C i).card) : ℝ) + k * ∑ v ∈ L, g v i)
    (d.mean_mono fun i => failed_count (o.size i) (o.sub i)) ?_
  rw [d.mean_add, d.mul_mean, d.mean_sum L g]
  exact add_le_add o.miss (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

theorem score_mean {r : Fin n → ℝ} :
    score (matrix A Y u F G C) r x = (F.law.prod G.law).mean
      (fun i => read A Y (word F G u i) (C i) r x) := by
  let d := F.law.prod G.law
  let f := fun y i => flag (adjacent A Y (word F G u i) (C i) x y) * r y
  change r x + (∑ y, d.prob (fun i => adjacent A Y (word F G u i) (C i) x y) * r y) =
    d.mean (fun i => r x + ∑ y, f y i)
  rw [d.mean_add, d.mean_const, d.mean_sum univ f]
  simp only [f, d.mean_mul, FiniteLaw.prob]

theorem mask_score (q : Calibration A Y G X Z u p k c T M E)
    (o : Output A Y u Z k M F G C V cl β δ b)
    (hx : x ∈ Y) (hv : v ∈ L) (hi : A.act X v ⊆ Y) :
    |score (matrix A Y u F G C) (clipped A p v) x - 1| ≤
      c/8 + 2*(k+1:ℝ) * failure A p c L u F G C x := by
  let d := F.law.prod G.law
  rw [score_mean, failure]
  have hp : 0 ≤ c/8 := div_nonneg q.positive.le (by norm_num)
  have h := d.abs_mean_sub_le_of_good
    (f := fun i => read A Y (word F G u i) (C i) (clipped A p v) x) (g := fun _ => 1)
    (P := fun i => A.evalFrom x (word F G u i) ∉
      RatioTwo.passes A p c L (word F G u i) (C i)) (b := 2*(k+1:ℝ))
    hp (fun _ hz => q.good_read hx hi (not_not.mp hz) hv)
    (fun i _ => read_bound (q.clip_nonneg v) (fun _ => min_le_right _ _) (o.size i))
  rwa [d.mean_const] at h

end Cerny.Weight
