module

public import Cerny.PhaseDiffuseNearby

/-!
# G13. Transporting nearby row pairs to a random sparse test
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

variable {n D L : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {M : Fin n → Fin n → ℝ} {x y : Fin n} {t E : ℝ}
    {v : List ι} {π : Equiv.Perm (Fin n)}

theorem row_nonneg (M : Fin n → Fin n → ℝ) (x y : Fin n) : 0 ≤ rowDist M x y :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem row_symm (M : Fin n → Fin n → ℝ) (x y : Fin n) : rowDist M x y = rowDist M y x :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem row_triangle (M : Fin n → Fin n → ℝ) (x y z : Fin n) :
    rowDist M x z ≤ rowDist M x y + rowDist M y z := by
  unfold rowDist
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

def discrepancy (M : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) (x : Fin n) :=
  ∑ z, |M x z - M (π x) (π z)|

theorem row_transport (M : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    rowDist M (π x) (π y) ≤ rowDist M x y + discrepancy M π x + discrepancy M π y := by
  unfold rowDist discrepancy
  rw [← Equiv.sum_comp π (fun z => |M (π x) z - M (π y) z|), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  linarith only [abs_sub_le (M (π x) (π z)) (M x z) (M y z),
    abs_sub_le (M (π x) (π z)) (M y z) (M (π y) (π z)),
    abs_sub_comm (M x z) (M (π x) (π z))]

def charge (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (v : List ι)
    (π : Equiv.Perm (Fin n)) (M : Fin n → Fin n → ℝ) (t : ℝ) (x : Fin n) : ℝ :=
  flag (x ∈ Y ∧ A.evalFrom x v ≠ π x) + discrepancy M π x / t

theorem disc_nonneg (M : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) (x : Fin n) :
    0 ≤ discrepancy M π x := sum_nonneg fun _ _ => abs_nonneg _

theorem charge_nonneg (ht : 0 < t) (x : Fin n) : 0 ≤ charge A Y v π M t x :=
  add_nonneg (flag_nonneg _) (div_nonneg (disc_nonneg _ _ _) ht.le)

theorem charge_bound (hp : Completion A Y v π D) (hm : dist M (twist M π) ≤ E)
    (ht : 0 < t) : ∑ x, charge A Y v π M t x ≤ D + E / t := by
  have hh : univ.filter (fun x => x ∈ Y ∧ A.evalFrom x v ≠ π x) =
      Y.filter (fun x => A.evalFrom x v ≠ π x) := by ext; simp
  unfold charge
  rw [sum_add_distrib, ← sum_div, Sparse.flag_sum, hh]
  exact add_le_add (Nat.cast_le.mpr hp.error) (div_le_div_of_nonneg_right hm ht.le)

theorem charge_leaves (ht : 0 < t) (hx : x ∈ Y) (he : charge A Y v π M t x < 1) :
    A.evalFrom x v = π x := by
  by_contra hn
  unfold charge at he
  rw [flag_of_true ⟨hx, hn⟩] at he
  linarith only [he, div_nonneg (disc_nonneg M π x) ht.le]

def ball (Y : Finset (Fin n)) (M : Fin n → Fin n → ℝ) (t : ℝ) (x : Fin n) :=
  Y.filter fun y => rowDist M x y ≤ t

def small (Y : Finset (Fin n)) (M : Fin n → Fin n → ℝ) (t : ℝ) (L : ℕ) :=
  Y.filter fun x => (ball Y M (2*t) x).card ≤ L

def tests (Y : Finset (Fin n)) (M : Fin n → Fin n → ℝ) (t : ℝ) (L : ℕ) (x : Fin n) :=
  if x ∈ small Y M t L then ball Y M (2*t) x else ∅

theorem tests_bound (x : Fin n) : (tests Y M t L x).card ≤ L := by
  unfold tests
  split
  · rename_i hx
    exact (mem_filter.mp hx).2
  exact Nat.zero_le _

def hit (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (v : List ι)
    (M : Fin n → Fin n → ℝ) (t : ℝ) (L : ℕ) (x y : Fin n) :=
  A.evalFrom x v ≠ A.evalFrom y v ∧
    A.evalFrom y v ∈ tests Y M t L (A.evalFrom x v)

theorem charge_pair (hp : Completion A Y v π D) (ht : 0 < t)
    (hx : x ∈ Y) (hy : y ∈ Y) (hne : x ≠ y) (hm : rowDist M x y < t) (L : ℕ) :
    1 ≤ flag (A.evalFrom x v ∈ Y \ small Y M t L) + flag (hit A Y v M t L x y) +
      charge A Y v π M t x + charge A Y v π M t y := by
  have h₁ : 0 ≤ charge A Y v π M t x := charge_nonneg ht x
  have h₂ : 0 ≤ charge A Y v π M t y := charge_nonneg ht y
  by_cases h : 1 ≤ charge A Y v π M t x + charge A Y v π M t y
  · exact by linarith only [h, flag_nonneg (hit A Y v M t L x y),
      flag_nonneg (A.evalFrom x v ∈ Y \ small Y M t L)]
  have he := charge_leaves ht hx (by linarith only [h, h₂] : charge A Y v π M t x < 1)
  have hf := charge_leaves ht hy (by linarith only [h, h₁] : charge A Y v π M t y < 1)
  by_cases hh : π x ∈ small Y M t L
  · have hu : discrepancy M π x + discrepancy M π y < t := by
      apply (div_lt_one ht).mp
      rw [add_div]
      unfold charge at h
      linarith only [h, flag_nonneg (x ∈ Y ∧ A.evalFrom x v ≠ π x),
        flag_nonneg (y ∈ Y ∧ A.evalFrom y v ≠ π y)]
    have hw : hit A Y v M t L x y := by
      unfold hit tests
      rw [he, hf, ite_eq_left hh]
      exact ⟨π.injective.ne hne, mem_filter.mpr ⟨(hp.keeps y).mpr hy, by
        linarith only [hm, hu, row_transport M π x y]⟩⟩
    rw [flag_of_true hw]
    linarith only [h₁, h₂, flag_nonneg (A.evalFrom x v ∈ Y \ small Y M t L)]
  have hw : A.evalFrom x v ∈ Y \ small Y M t L := by
    rw [he]
    exact mem_sdiff.mpr ⟨(hp.keeps x).mpr hx, hh⟩
  rw [flag_of_true hw]
  linarith only [h₁, h₂, flag_nonneg (hit A Y v M t L x y)]

end Cerny.Diffuse
