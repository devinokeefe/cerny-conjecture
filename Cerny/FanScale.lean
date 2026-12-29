module

public import Cerny.FanFinite
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Case B, Part 5.2. The multiplicative scales

All factors depend only on the reciprocal density bound r and desired
fan size s. The number of scales is fixed at 4r. We take s steps for
the star growth test. This still gives a polynomial word length in s.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

/-- A cell cutoff that is also the number of multiplicative scales. -/
def cut (r : ℕ) : ℕ := 4 * r

def width (r s : ℕ) : ℕ := r * (r * s) + r * s

def precision (r s : ℕ) : ℕ := 4 * r * (width r s + 1) ^ (cut r + 1)

def intervals (r s : ℕ) : ℕ :=
  1 + 4 * r * (1 + 2 * width r s) ^ (2 * cut r) * width r s * precision r s

def command (r s : ℕ) : ℕ := 1 + width r s ^ 2 * (2 * s)

def reserve (r s : ℕ) : ℕ :=
  intervals r s * (command r s + 2 * cut r * command r s) +
    (command r s + width r s * command r s + 2)

def factor (r s : ℕ) : ℕ :=
  2 * s + 4 * reserve r s + (1 + (width r s + 1) * (4 * reserve r s) + 1)

/-- Multiplying this by the number of states gives the word horizon. -/
def cost (r s : ℕ) : ℕ :=
  1 + (cut r * factor r s ^ cut r + cut r * factor r s ^ cut r) +
    factor r s ^ cut r

variable {r s n L : ℕ}

theorem factor_pos (r s : ℕ) : 0 < factor r s := by
  unfold factor
  omega

theorem factor_room (r s L : ℕ) :
    2 * s * L + 4 * (reserve r s * L) ≤ factor r s * L := by
  unfold factor
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4]
  omega

/-- B5.2.8. The prescribed multipliers give all the additive margins. -/
theorem round_at (hr : 0 < r) (hn : n ≤ L) (s : ℕ) :
    Round n s r (cut r) (width r s) (command r s * L)
      (reserve r s * L) (2 * s * L) (4 * (reserve r s * L))
      (factor r s * L) (precision r s) (intervals r s) := by
  have he : 0 < intervals r s := by unfold intervals; omega
  have hd : width r s ^ 2 * (2 * s * L) ≤ command r s * L := by
    unfold command
    rw [Nat.add_mul, Nat.mul_assoc (width r s ^ 2)]
    omega
  have hu : command r s * L ≤ reserve r s * L := by
    rw [reserve]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨hr, le_rfl, he, le_rfl, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_⟩
  · unfold command
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc (width r s ^ 2)]
    omega
  · have hn₂ := Nat.mul_le_mul_left 2 hn
    unfold reserve
    rw [Nat.add_mul, Nat.add_mul (_ + _), Nat.add_mul (command r s), Nat.mul_assoc (width r s)]
    omega
  · omega
  · have hh :
        (L + (width r s + 1) * (4 * (reserve r s * L)) + L) ≤ factor r s * L := by
      rw [factor, Nat.add_mul (2 * s + _)]
      refine le_trans ?_ (Nat.le_add_left _ _)
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      exact le_rfl
    omega
  · exact Nat.le_add_left _ _
  · rw [reserve, Nat.add_mul (intervals r s * _), Nat.mul_assoc (intervals r s),
      Nat.add_mul (command r s), Nat.mul_assoc (2 * cut r)]
    exact Nat.le_add_right _ _

/-- B5.2.9. A bounded multiplicative loss at one of the fixed scales. -/
theorem multiplicative_step (f : ℕ → ℝ) (hn : 0 < n)
    (h₀ : f 0 ≤ n) (hf : ∀ j, 0 ≤ f j) (hk : (n : ℝ) ≤ r * f (cut r)) :
    ∃ i < cut r, (9 / 8) * f i < 2 * f (i+1) := by
  by_contra! h
  have hprod (j : ℕ) (hj : j ≤ cut r) : (3 / 2 : ℝ) ^ j * f j ≤ f 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : (3 / 2 : ℝ) * f (j+1) ≤ f j := by linarith [h j hj, hf (j+1)]
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans (ih (by omega))
  have hpow : (r : ℝ) < (3 / 2 : ℝ) ^ cut r := by
    have h₁ := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) (cut r)
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h₁
    apply lt_of_lt_of_le _ h₁
    unfold cut
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hpos := pos_of_mul_pos_right ((Nat.cast_pos.mpr hn).trans_le hk) (Nat.cast_nonneg r)
  exact (hk.trans_lt (mul_lt_mul_of_pos_right hpow hpos)).not_ge
    ((hprod _ le_rfl).trans h₀)

theorem cost_eq (r s n : ℕ) :
    cost r s * n = n +
      (cut r * (factor r s ^ cut r * n) + cut r * (factor r s ^ cut r * n)) +
      factor r s ^ cut r * n := by
  unfold cost
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {R : Finset σ} {β : ℝ} {a b : σ}

/-- B5.2.10. The finite all-pairs fan theorem. Failure only uses
the physical size bound, the protection budget and a large-class test,
with the latter required solely for the initial separation. -/
theorem fan_polynomial (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (hc : A.LargeCongruences β) (hr : 0 < r)
    (hdense : Fintype.card σ ≤ R.card * r)
    (hk : (cut r : ℝ) < β * Fintype.card σ)
    (hs : (Fintype.card σ : ℝ) < (9 / 8 : ℝ)^s)
    (hp : A.Protected R (cost r s * Fintype.card σ))
    (hne : a ≠ b) : A.FanAt a b R s (cost r s * Fintype.card σ) := by
  let n := Fintype.card σ
  let N := fun i : ℕ => factor r s ^ i * n
  have hbudget : n + (cut r * N (cut r) + cut r * N (cut r)) + N (cut r) =
      cost r s * Fintype.card σ := (cost_eq r s n).symm
  have hmax : A.Protected R (N (cut r)) :=
    hp.mono (by rw [← hbudget]; omega)
  let f := fun i => capacity A (N i)
  obtain ⟨i, hi, hstep⟩ := multiplicative_step f A.card_pos
    (Packing.bound _) (fun _ => Packing.nonneg _) (density_capacity hmax hdense)
  let L := N i
  have hL : n ≤ L := Nat.le_mul_of_pos_left _ (pow_pos (factor_pos r s) _)
  have he : factor r s * L = N (i+1) := by
    unfold L N
    rw [pow_succ', Nat.mul_assoc]
  have htime : factor r s * L ≤ N (cut r) := by
    rw [he]
    exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right (factor_pos r s) hi)
  have hraise : Raising A (2 * s * L) (4 * (reserve r s * L)) := by
    refine raising_of_capacity hconn hL (by rw [Nat.mul_comm 2 s]; ring_nf; exact le_rfl)
      hs (hstep.trans_le ?_)
    exact mul_le_mul_of_nonneg_left (capacity_antitone A
      ((factor_room r s L).trans_eq he)) (by norm_num)
  have ht := Nat.mul_le_mul_left (cut r) htime
  exact fan_at_round hconn hsync hc (round_at hr hL s) hp hraise hdense hk
    (by rw [← hbudget]; omega) hne

end Cerny.Fan
