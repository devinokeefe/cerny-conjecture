module

public import Cerny.ChartTrajectory

/-!
# Case B, Part 6.3. A floor given by deterministic translates

Use the sparse mixer W in the return word W a itself. Thus the row
on one return is exactly m pushed by a where m is the mean row of W.
Every term in the trajectory sum is m pushed through a deterministic
word, namely a followed by a fixed suffix of the selected path.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*}

def pathWord (P : Ω → List α) : List Ω → List α
  | [] => []
  | i :: is => P i ++ pathWord P is

def pathTerms (a : List α) (P : Ω → List α) : List Ω → List (List α)
  | [] => []
  | _ :: is => (a ++ pathWord P is) :: pathTerms a P is

@[simp] theorem length_pathTerms (a : List α) (P : Ω → List α) (is : List Ω) :
    (pathTerms a P is).length = is.length := by
  induction is <;> simp_all [pathTerms]

theorem length_pathWord {P : Ω → List α} {L : ℕ} (h : ∀ i, (P i).length ≤ L)
    (is : List Ω) : (pathWord P is).length ≤ is.length * L := by
  induction is with
  | nil => simp [pathWord]
  | cons i is ih =>
    simp only [pathWord, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h i) ih).trans_eq (Nat.add_comm _ _)

theorem length_of_mem_pathTerms {a : List α} {P : Ω → List α} {L : ℕ}
    (ha : a.length ≤ L) (h : ∀ i, (P i).length ≤ L)
    (is : List Ω) (v : List α) (hv : v ∈ pathTerms a P is) : v.length ≤ is.length * L := by
  induction is with
  | nil => simp [pathTerms] at hv
  | cons i is ih =>
    simp only [pathTerms, List.mem_cons] at hv
    simp only [List.length_cons, Nat.succ_mul]
    rcases hv with rfl|hv
    · rw [List.length_append]
      exact (Nat.add_le_add ha (length_pathWord h is)).trans_eq (Nat.add_comm _ _)
    · exact (ih hv).trans (Nat.le_add_right _ _)

variable [Fintype σ] [DecidableEq σ] (A : DFA α σ)

def translateSum (m : σ → ℝ) : List (List α) → σ → ℝ
  | [] => 0
  | t :: ts => A.pushRow t m + translateSum m ts

theorem push_nonneg {m : σ → ℝ} (hm : ∀ x, 0 ≤ m x) (v : List α) (y : σ) :
    0 ≤ A.pushRow v m y := by
  rw [DFA.pushRow_apply]
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hm]

theorem push_ge {m : σ → ℝ} (hm : ∀ x, 0 ≤ m x) (v : List α) (x : σ) :
    m x ≤ A.pushRow v m (A.evalFrom x v) := by
  rw [DFA.pushRow_apply]
  have h := Finset.single_le_sum
    (f := fun y => if A.evalFrom y v = A.evalFrom x v then m y else 0)
    (fun y _ => by split <;> simp [hm]) (Finset.mem_univ x)
  simpa using h

theorem translateSum_nonneg {m : σ → ℝ} (hm : ∀ x, 0 ≤ m x)
    (ts : List (List α)) (x : σ) : 0 ≤ translateSum A m ts x := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (push_nonneg A hm t x) ih

theorem trajectory_lower {k τ : ℝ} (hk : 0 ≤ k) {m : σ → ℝ}
    (hm : ∀ x, 0 ≤ m x) (a : List α) (P : Ω → List α) (is : List Ω) (x : σ) :
    let B := fun y => k * A.pushRow a m y < 1 - τ / 2
    let f := fun i y => A.evalFrom y (P i)
    (is.length - (badCount f B x is : ℝ)) * (1 - τ / 2) ≤
      k * translateSum A m (pathTerms a P is) (A.evalFrom x (pathWord P is)) := by
  let B := fun y => k * A.pushRow a m y < 1 - τ / 2
  let f := fun i y => A.evalFrom y (P i)
  induction is generalizing x with
  | nil => simp [pathTerms, translateSum, badCount]
  | cons i is ih =>
    let y := f i x
    have hfirst : (1 - (↑(if B y then 1 else 0 : ℕ) : ℝ)) * (1 - τ / 2)
        ≤ k * A.pushRow a m y := by
      by_cases h : B y
      · simp only [h, ite_true, Nat.cast_one, sub_self, zero_mul]
        exact mul_nonneg hk (push_nonneg A hm a y)
      · simp only [h, ite_false, Nat.cast_zero, sub_zero, one_mul]
        exact le_of_not_gt h
    have hge := mul_le_mul_of_nonneg_left
      (push_ge A (push_nonneg A hm a) (pathWord P is) y) hk
    have h := add_le_add (hfirst.trans hge) (ih y)
    dsimp only
    simp only [pathTerms, translateSum, Pi.add_apply, pathWord, List.length_cons,
      DFA.evalFrom_of_append, DFA.pushRow_append, badCount, Nat.cast_add, Nat.cast_one,
      mul_add]
    apply le_trans _ h
    change ((is.length : ℝ) + 1 - ((↑(if B y then 1 else 0 : ℕ) : ℝ) +
      badCount f B y is)) * (1 - τ / 2) ≤ _
    exact le_of_eq (by ring)

end Cerny.Chart
