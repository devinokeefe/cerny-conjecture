module

public import Cerny.RecordsWeightInput
public import Cerny.RatioTwoRows

/-!
# G. Clipped readings on retained cells

A passing cell has total mass below two. Clipping each entry at two
leaves its total unchanged. The same clipped entries bound readings
on discarded cells, independently of fibre multiplicities.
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

def clipped (A : DFA ι (Fin n)) (p : Fin n → ℝ) (v : List ι) (x : Fin n) :=
  min (A.pushRow v p x) 2

def score (K : Fin n → Fin n → ℝ) (r : Fin n → ℝ) (x : Fin n) :=
  r x + ∑ y, K x y * r y

def read (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (w : List ι) (Z : Finset (Fin n))
    (r : Fin n → ℝ) (x : Fin n) :=
  score (fun x y => flag (adjacent A Y w Z x y)) r x

theorem read_eq (hx : x ∈ Y) (hz : A.evalFrom x w ∈ Z) (r : Fin n → ℝ) :
    read A Y w Z r x = ∑ y ∈ cell A Y w (A.evalFrom x w), r y := by
  classical
  have he : univ.filter (adjacent A Y w Z x) = (cell A Y w (A.evalFrom x w)).erase x := by
    ext y
    simp only [mem_filter, mem_univ, true_and, adjacent, cell, mem_erase, hx, hz, and_true]
    rw [show x ≠ y ↔ y ≠ x from ne_comm,
      show A.evalFrom x w = A.evalFrom y w ↔ A.evalFrom y w = A.evalFrom x w from eq_comm]
    tauto
  rw [read, score, ← add_sum_erase _ r (show x ∈ cell A Y w (A.evalFrom x w) from
    mem_filter.mpr ⟨hx,rfl⟩), ← he, sum_filter]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases h : adjacent A Y w Z x y <;> simp [h]

theorem read_bound {r : Fin n → ℝ} (hr : ∀ x, 0 ≤ r x) (hr' : ∀ x, r x ≤ 2)
    (hs : ∀ z ∈ Z, (cell A Y w z).card = k) :
    |read A Y w Z r x - 1| ≤ 2*(k+1:ℝ) := by
  let f := fun y => flag (adjacent A Y w Z x y)
  have hn : 0 ≤ ∑ y, f y * r y := sum_nonneg fun y _ =>
    mul_nonneg (flag_nonneg _) (hr y)
  have hu : ∑ y, f y * r y ≤ (k:ℝ)*2 := by
    refine (sum_le_sum (s := univ) (fun y _ =>
      mul_le_mul_of_nonneg_left (hr' y) (flag_nonneg (adjacent A Y w Z x y)))).trans ?_
    rw [← sum_mul, row_sum hs]
    gcongr
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (flag_le_one _)).trans
      (Nat.cast_le.mpr (Nat.sub_le _ _))
  change |r x + (∑ y, f y * r y) - 1| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hn, hu, hr x, hr' x, Nat.cast_nonneg (α := ℝ) k]

namespace Calibration

variable (q : Calibration A Y G X Z u p k c T M E)
include q

theorem nonneg (v : List ι) (x : Fin n) : 0 ≤ A.pushRow v p x := by
  by_cases hx : x ∈ A.act X v
  · exact q.positive.le.trans (RatioTwo.pushed_floor q.positive q.floor q.zero hx)
  rw [RatioTwo.pushed_zero q.zero hx]

theorem clip_nonneg (v : List ι) (x : Fin n) : 0 ≤ clipped A p v x :=
  le_min (q.nonneg v x) (by norm_num)

theorem close_mask (h : |clipped A p v x - clipped A p v y| < c) :
    x ∈ A.act X v ↔ y ∈ A.act X v := by
  have hf (z : Fin n) (hz : z ∈ A.act X v) : c ≤ clipped A p v z :=
    le_min (RatioTwo.pushed_floor q.positive q.floor q.zero hz) (by linarith only [q.low])
  have he (z : Fin n) (hz : z ∉ A.act X v) : clipped A p v z = 0 := by
    rw [clipped, RatioTwo.pushed_zero q.zero hz]
    norm_num
  constructor
  · intro hx
    by_contra hy
    linarith only [hf x hx, he y hy, (abs_lt.mp h).2]
  intro hy
  by_contra hx
  linarith only [hf y hy, he x hx, (abs_lt.mp h).1]

theorem good_read {H : Finset (Fin n)} (hx : x ∈ Y) (hi : A.act X v ⊆ Y)
    (hz : A.evalFrom x w ∈ RatioTwo.passes A p c L w H) (hv : v ∈ L) :
    |read A Y w H (clipped A p v) x - 1| ≤ c/8 := by
  obtain ⟨hm,ht⟩ := mem_filter.mp hz
  have ht := ht v hv
  have hp : A.pushRow (v ++ w) p (A.evalFrom x w) =
      ∑ i ∈ cell A Y w (A.evalFrom x w), A.pushRow v p i := by
    rw [DFA.pushRow_append, DFA.pushRow_apply, cell, sum_filter]
    symm
    apply sum_subset (subset_univ _)
    intro i _ hn
    rw [RatioTwo.pushed_zero q.zero (fun hi' => hn (hi hi')), ite_self]
  rw [read_eq hx hm]
  rw [hp] at ht
  refine le_trans (le_of_eq ?_) ht.le
  congr 2
  apply sum_congr rfl
  intro y hy
  have hy' := single_le_sum (f := fun i => A.pushRow v p i) (fun i _ => q.nonneg v i) hy
  exact min_eq_left (by linarith only [hy', q.low, (abs_lt.mp ht).2])

end Calibration
end Cerny.Weight
