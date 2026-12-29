module

public import Cerny.FiniteLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# B.4. Entropy of a finite subset

The sampling argument uses uniform laws on subsets, including both sides
of a conditioning event. We keep counts unnormalized until the final
comparison to avoid any logarithm of a ratio with zero denominator.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Sampling

open Finset Real

def massLog (x : ℝ) : ℝ := x * log x

def hell (x y : ℝ) : ℝ := (√x - √y) ^ 2

lemma hell_nonneg (x y : ℝ) : 0 ≤ hell x y := sq_nonneg _

/-- B.4.13. The scalar Hellinger estimate. The reference y is positive.
A zero observed count gives equality. -/
theorem hell_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    hell x y ≤ massLog x - x * log y - x + y := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simp [hell, massLog, sq_sqrt hy.le]
  have h₁ : 0 < √y := sqrt_pos.mpr hy
  have h₂ : 0 < √x := sqrt_pos.mpr hx
  have h := log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [log_div h₁.ne' h₂.ne', log_sqrt hy.le, log_sqrt hx.le] at h
  have hm := mul_le_mul_of_nonneg_left h hx.le
  have hi : x * (√y / √x) = √x * √y := by
    rw [← mul_div_assoc, div_eq_iff h₂.ne']
    linarith [congrArg (fun v => v * √y) (sq_sqrt hx.le)]
  rw [mul_sub, mul_sub, hi] at hm
  unfold hell massLog
  linarith [sq_sqrt hx.le, sq_sqrt hy.le]

lemma massLog_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    massLog x ≤ x * log y := by
  rcases hx.eq_or_lt with he | he
  · subst x
    simp [massLog]
  exact mul_le_mul_of_nonneg_left (log_le_log he hxy) hx

/-- B.4.14. One coordinate of the entropy split controls the subevent's
Hellinger discrepancy. A zero total count is handled separately. -/
theorem split_hell {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hq : 0 < q) (hs : p + q = 1) :
    hell a (p * (a + b)) ≤
      massLog a + massLog b - massLog (a + b) - a * log p - b * log q := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha₀ : a = 0 := by linarith
    have hb₀ : b = 0 := by linarith
    simp [ha₀, hb₀, hell, massLog]
  have h₁ := hell_le ha (mul_pos hp h)
  have h₂ := (hell_nonneg _ _).trans (hell_le hb (mul_pos hq h))
  rw [log_mul hp.ne' h.ne'] at h₁
  rw [log_mul hq.ne' h.ne'] at h₂
  unfold massLog at *
  linarith [congrArg (fun t => t * (a + b)) hs]

variable {Q : Type*}

/-- Number of maps sending i to y. -/
def count (F : Finset (Q → Q)) (i y : Q) : ℝ := ∑ f ∈ F, flag (f i = y)

lemma count_nonneg (F : Finset (Q → Q)) (i y : Q) : 0 ≤ count F i y :=
  sum_nonneg fun _ _ => flag_nonneg _

lemma count_le_card (F : Finset (Q → Q)) (i y : Q) : count F i y ≤ F.card := by
  calc
    _ ≤ ∑ _ ∈ F, (1 : ℝ) := sum_le_sum fun _ _ => flag_le_one _
    _ = _ := by simp

lemma count_partition {F C D : Finset (Q → Q)} [DecidableEq (Q → Q)]
    (hd : Disjoint C D) (he : C ∪ D = F) (i y : Q) :
    count C i y + count D i y = count F i y := by
  subst F
  exact (sum_union hd).symm

variable [Fintype Q]

lemma count_weighted (F : Finset (Q → Q)) (i : Q) (w : Q → ℝ) :
    ∑ y, count F i y * w y = ∑ f ∈ F, w (f i) := by
  unfold count
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_eq_single_of_mem (f i) (mem_univ _)]
  · rw [flag_of_true rfl, one_mul]
  · intro y _ hne
    rw [flag_of_false hne.symm, zero_mul]

lemma count_sum (F : Finset (Q → Q)) (i : Q) : ∑ y, count F i y = F.card := by
  simpa using count_weighted F i (fun _ => 1)

/-- Entropy of one output multiplied by the number of maps. -/
def entropy (F : Finset (Q → Q)) (i : Q) : ℝ :=
  massLog F.card - ∑ y, massLog (count F i y)

lemma entropy_nonneg (F : Finset (Q → Q)) (i : Q) : 0 ≤ entropy F i := by
  apply sub_nonneg.mpr
  have h := sum_le_sum (s := univ) fun y _ =>
    massLog_le (count_nonneg F i y) (count_le_card F i y)
  rw [← sum_mul, count_sum] at h
  exact h

/-- B.4.15. The entropy of one output is at most log n, in count units. -/
theorem entropy_le [Nonempty Q] {F : Finset (Q → Q)} (hf : F.Nonempty) (i : Q) :
    entropy F i ≤ F.card * log (Fintype.card Q) := by
  let n : ℝ := Fintype.card Q
  let M : ℝ := F.card
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < M := Nat.cast_pos.mpr (card_pos.mpr hf)
  have h (y : Q) : 0 ≤ massLog (count F i y) - count F i y * log (M / n) -
      count F i y + M / n :=
    (hell_nonneg _ _).trans (hell_le (count_nonneg F i y) (div_pos hm hn))
  have hs := sum_nonneg (s := univ) fun y _ => h y
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, count_sum,
    sum_const, card_univ, nsmul_eq_mul, log_div hm.ne' hn.ne'] at hs
  have he : n * (M / n) = M := by field_simp
  change M * log M - _ ≤ M * log n
  change 0 ≤ _ - M * (log M - log n) - M + n * (M / n) at hs
  linarith

end Cerny.Phase.Sampling
