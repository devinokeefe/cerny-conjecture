module

public import Cerny.CorrectionRank
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Choose

/-!
# Case B, §8.3. From a signed maximal score to the final rank bound

Directly summing the pair collision probabilities costs δ times the square
of the ℓ¹ norm. This avoids a further union bound over the marked positions.
-/

@[expose] public section

noncomputable section

open Module

namespace Cerny

universe u v r

variable {α : Type u} {σ : Type v} {Ω : Type r}

/-- A real row with integer coordinates. -/
def IntegralRow (e : σ → ℝ) : Prop := ∀ x, ∃ z : ℤ, e x = (z : ℝ)

theorem IntegralRow.sub {e f : σ → ℝ} (he : IntegralRow e) (hf : IntegralRow f) :
    IntegralRow (e - f) := by
  intro x
  obtain ⟨z, hz⟩ := he x
  obtain ⟨w, hw⟩ := hf x
  exact ⟨z - w, by simp [hz, hw]⟩

variable [Fintype σ]

def massAbs (e : σ → ℝ) : ℝ := ∑ x, |e x|

def score (e : σ → ℝ) : ℝ := ∑ x, (e x)^2

theorem massAbs_nonneg (e : σ → ℝ) : 0 ≤ massAbs e :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem score_nonneg (e : σ → ℝ) : 0 ≤ score e :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem abs_le_massAbs (e : σ → ℝ) (x : σ) : |e x| ≤ massAbs e :=
  Finset.single_le_sum (f := fun y => |e y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

/-- B8.3.1. A strict score gap below one forces exact agreement. -/
theorem IntegralRow.zero_of_score_lt_one {e : σ → ℝ} (he : IntegralRow e)
    (hs : score e < 1) : e = 0 := by
  funext x
  change e x = 0
  by_contra h
  obtain ⟨z, hz⟩ := he x
  have hn : z ≠ 0 := by
    intro h0
    exact h (by simp [hz, h0])
  have h1 : 1 ≤ |e x| := by
    rw [hz]
    exact_mod_cast Int.one_le_abs hn
  have h2 : (e x)^2 ≤ score e := Finset.single_le_sum
    (f := fun y => (e y)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  exact (not_lt_of_ge (((one_le_sq_iff_one_le_abs _).mpr h1).trans h2)) hs

variable [DecidableEq σ]

/-- B8.3.2. Summing a deterministic fibre preserves integral coordinates. -/
theorem IntegralRow.push (A : DFA α σ) (w : List α) {e : σ → ℝ}
    (he : IntegralRow e) : IntegralRow (A.pushRow w e) := by
  choose z hz using he
  intro y
  refine ⟨∑ x, if A.evalFrom x w = y then z x else 0, ?_⟩
  simp only [DFA.pushRow_apply, hz, Int.cast_sum, apply_ite Int.cast, Int.cast_zero]

variable [Fintype Ω]

/-- Probability that two specified inputs have equal outputs. -/
def collision (A : DFA α σ) (p : Ω → ℝ) (W : Ω → List α) (x y : σ) : ℝ :=
  ∑ i, if A.evalFrom y (W i) = A.evalFrom x (W i) then p i else 0

/-- B8.3.3. The expected reading at a transported mark uses pair collisions. -/
theorem expected_pushRow (A : DFA α σ) (p : Ω → ℝ) (W : Ω → List α)
    (e : σ → ℝ) (x : σ) :
    (∑ i, p i * A.pushRow (W i) e (A.evalFrom x (W i))) =
      ∑ y, e y * collision A p W x y := by
  simp only [DFA.pushRow_apply, collision, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [mul_comm]

/-- B8.3.4. Only collisions among marked states need to be controlled. -/
theorem expected_pushRow_close (A : DFA α σ) (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (W : Ω → List α)
    (e : σ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ x y, e x ≠ 0 → e y ≠ 0 → x ≠ y → collision A p W x y ≤ δ)
    (x : σ) (hx : e x ≠ 0) :
    |(∑ i, p i * A.pushRow (W i) e (A.evalFrom x (W i))) - e x| ≤ massAbs e * δ := by
  have h : e x = ∑ y, e y * (if x = y then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  rw [expected_pushRow, h, ← Finset.sum_sub_distrib, massAbs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  by_cases hy : e y = 0
  · simp [hy]
  by_cases hxy : x = y
  · subst y
    simp [collision, hp1, mul_nonneg (abs_nonneg _) hδ]
  have h0 : 0 ≤ collision A p W x y := Finset.sum_nonneg fun i _ => by
    split
    · exact hp i
    · exact le_rfl
  rw [ite_eq_right hxy, mul_zero, sub_zero, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (hc x y hx hy hxy) (abs_nonneg _)

/-- B8.3.5. Average signed cross term from a reading estimate on the support. -/
theorem expected_pairing_close (A : DFA α σ) (p : Ω → ℝ) (W : Ω → List α)
    (e : σ → ℝ) (f : Ω → σ → ℝ) {η : ℝ}
    (hread : ∀ x, e x ≠ 0 →
      |(∑ i, p i * f i (A.evalFrom x (W i))) - e x| ≤ η) :
    |(∑ i, p i * ∑ y, A.pushRow (W i) e y * f i y) - score e| ≤ massAbs e * η := by
  have hpair : (∑ i, p i * ∑ y, A.pushRow (W i) e y * f i y) =
      ∑ x, e x * ∑ i, p i * f i (A.evalFrom x (W i)) := by
    simp only [DFA.pushRow_pairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hpair, score, ← Finset.sum_sub_distrib, massAbs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  by_cases hx : e x = 0
  · simp [hx]
  rw [sq, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hread x hx) (abs_nonneg _)

omit [DecidableEq σ] in
/-- B8.3.6. The deterministic identity used on each draw. -/
theorem score_sub (e f : σ → ℝ) :
    score (f - e) = score f + score e - 2 * (∑ x, e x * f x) := by
  simp only [score, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- B8.3.7. The discrepancy is measured by a squared score. The signed initial and
terminal corrections need not have the same support. -/
theorem expected_score_discrepancy (A : DFA α σ) (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (W : Ω → List α)
    (e : σ → ℝ) (f : Ω → σ → ℝ) {δ η : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ x y, e x ≠ 0 → e y ≠ 0 → x ≠ y → collision A p W x y ≤ δ)
    (hmax : ∀ i, score (f i) ≤ score e)
    (hread : ∀ x, e x ≠ 0 → |(∑ i, p i * f i (A.evalFrom x (W i))) - e x| ≤ η) :
    (∑ i, p i * score (f i - A.pushRow (W i) e)) ≤
      massAbs e * (massAbs e * δ) + 2 * (massAbs e * η) := by
  have hdiag := (abs_le.mp (expected_pairing_close A p W e
    (fun i => A.pushRow (W i) e) (expected_pushRow_close A p hp hp1 W e hδ hc))).2
  have hcross := (abs_le.mp (expected_pairing_close A p W e f hread)).1
  have hf : (∑ i, p i * score (f i)) ≤ score e := by
    calc
      _ ≤ ∑ i, p i * score e :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax i) (hp i)
      _ = score e := by rw [← Finset.sum_mul, hp1, one_mul]
  have hpush : (∑ i, p i * score (A.pushRow (W i) e)) - score e ≤
      massAbs e * (massAbs e * δ) := by
    simpa only [score, sq] using hdiag
  have hexp :
      (∑ i, p i * score (f i - A.pushRow (W i) e)) =
      (∑ i, p i * score (f i)) + (∑ i, p i * score (A.pushRow (W i) e)) -
      2 * (∑ i, p i * ∑ y, A.pushRow (W i) e y * f i y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [score_sub]; ring
  rw [hexp]
  linarith only [hpush, hcross, hf]

/-- B8.3.8. Quantitative common-row rank bound. The readout tolerance η and
pair-collision bound δ are absolute. The full error fraction is at most
M²δ + 2Mη, where M is the ℓ¹ mass of the initial correction. -/
theorem rank_le_of_maximal_score (A : DFA α σ)
    (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (a e : σ → ℝ) (he : IntegralRow e) (hmass : massAbs e < ∑ x, a x)
    (L : Submodule ℝ (σ → ℝ)) (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (B : Ω → List α) (r δ η : ℝ) (hδ : 0 ≤ δ)
    (hr : ∀ i, r ≤ (A.rank (B i) : ℝ))
    (f : List α → Ω → σ → ℝ)
    (hclose : ∀ u : List α, u.length < Fintype.card σ → ∀ i,
      A.pushRow (u ++ B i) a - f u i ∈ L)
    (hint : ∀ u : List α, u.length < Fintype.card σ → ∀ i, IntegralRow (f u i))
    (hmax : ∀ u : List α, u.length < Fintype.card σ → ∀ i, score (f u i) ≤ score e)
    (hcoll : ∀ u : List α, u.length < Fintype.card σ →
      ∀ x y, e x ≠ 0 → e y ≠ 0 → x ≠ y → collision A p (fun i => u ++ B i) x y ≤ δ)
    (hread : ∀ u : List α, u.length < Fintype.card σ →
      ∀ x, e x ≠ 0 → |(∑ i, p i * f u i (A.evalFrom x (u ++ B i))) - e x| ≤ η) :
    r ≤ (finrank ℝ L : ℝ) + (Fintype.card σ : ℝ) *
      (massAbs e * (massAbs e * δ) + 2 * (massAbs e * η)) := by
  have hsum : (∑ x, (a - e) x) ≠ 0 := by
    have hm : (∑ x, e x) ≤ massAbs e := Finset.sum_le_sum fun _ _ => le_abs_self _
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact (sub_pos.mpr (hm.trans_lt hmass)).ne'
  refine rank_le_of_common_row A hconn hsync (a - e) hsum L p hp hp1 B r _ hr
    (fun u i => score (f u i - A.pushRow (u ++ B i) e))
    (fun _ _ _ => score_nonneg _) ?_ ?_
  · intro u hu
    exact expected_score_discrepancy A p hp hp1 (fun i => u ++ B i) e (f u) hδ
      (hcoll u hu) (hmax u hu) (hread u hu)
  · intro u hu i h
    have heq := sub_eq_zero.mp
      (((hint u hu i).sub (he.push A (u ++ B i))).zero_of_score_lt_one h)
    rw [map_sub, ← heq]
    exact hclose u hu i

end Cerny

