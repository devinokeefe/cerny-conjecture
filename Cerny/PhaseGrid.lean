module

public import Cerny.PhaseCells
public import Cerny.RecordsLaw

/-!
# B.2. A concrete scale menu

Take a square array of (m+1)² entries with regularization 2^i/n³ and
tangent scale 32·2^j/n. A single choice of j works at all i for each
unshifted base loss. The sole size assumption is 2n⁴ ≤ 2^m.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset

/-- Exact menu conditions needed by the simultaneous translation step.
Only the first m+1 scales matter. Subsequent indices may repeat the last one. -/
structure Menu {T : Type*} [Fintype T] (D : Grid T) (n m : ℕ) where
  t : ℕ → ℝ
  first : t 0 = 1 / (n : ℝ) ^ 3
  last : 2 * n ≤ t m
  step : ∀ i < m, t (i + 1) = 2 * t i
  weight : ∀ x, 1 ≤ (m + 1 : ℝ) ^ 2 * D.law.wt x
  cover : ∀ q : ℝ, 0 ≤ q → q ≤ (n : ℝ) ^ 2 →
    ∃ δ : ℝ, 32 * (q + 1 / n) ≤ δ ∧ δ ≤ 64 * (q + 1 / n) ∧
      ∀ i, ∃ x, D.t x = t i ∧ D.δ x = δ

abbrev MenuIndex (m : ℕ) := Fin (m + 1) × Fin (m + 1)

def dyadicGrid (n m : ℕ) (hn : 0 < n) : Grid (MenuIndex m) where
  law := FiniteLaw.uniformOn univ univ_nonempty
  t x := (2 : ℝ) ^ x.1.val / (n : ℝ) ^ 3
  δ x := 32 * (2 : ℝ) ^ x.2.val / n
  t_nonneg _ := by positivity
  δ_pos _ := by positivity

lemma dyadic_ceiling {m : ℕ} {x : ℝ} (hx : 1 ≤ x) (hm : x ≤ 2 ^ m) :
    ∃ j : Fin (m + 1), x ≤ (2 : ℝ) ^ j.val ∧ (2 : ℝ) ^ j.val ≤ 2 * x := by
  classical
  have h : ∃ j : ℕ, x ≤ 2 ^ j := ⟨m, hm⟩
  let j := Nat.find h
  have hj : j ≤ m := Nat.find_min' h hm
  refine ⟨⟨j, Nat.lt_succ_of_le hj⟩, Nat.find_spec h, ?_⟩
  change (2 : ℝ) ^ j ≤ 2 * x
  by_cases hzero : j = 0
  · rw [hzero, pow_zero]
    linarith
  have hp : (2 : ℝ) ^ (j - 1) < x :=
    lt_of_not_ge (Nat.find_min h (show j - 1 < j by omega))
  calc
    _ = (2 : ℝ) ^ (j - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    _ ≤ _ := by rw [pow_succ]; linarith

lemma dyadic_tangent {n m : ℕ} (hn : 0 < n) (hm : 2 * (n : ℝ) ^ 4 ≤ 2 ^ m)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ (n : ℝ) ^ 2) :
    ∃ j : Fin (m + 1), 32 * (q + 1 / n) ≤ 32 * (2 : ℝ) ^ j.val / n ∧
      32 * (2 : ℝ) ^ j.val / n ≤ 64 * (q + 1 / n) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hp : 0 < (n : ℝ) := by positivity
  have hx : 1 ≤ n * q + 1 := by linarith [mul_nonneg hp.le hq]
  have hpow : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 :=
    pow_le_pow_right₀ hn' (by decide)
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn'
  have hmax : n * q + 1 ≤ (2 : ℝ) ^ m :=
    by linarith [mul_le_mul_of_nonneg_left hq' hp.le]
  obtain ⟨j, hj, hj'⟩ := dyadic_ceiling hx hmax
  refine ⟨j, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

/-- B.2.52. The grid has the stated budget and covers all possible losses. -/
def dyadicMenu (n m : ℕ) (hn : 0 < n) (hm : 2 * (n : ℝ) ^ 4 ≤ 2 ^ m) :
    Menu (dyadicGrid n m hn) n m where
  t i := (2 : ℝ) ^ min i m / (n : ℝ) ^ 3
  first := by simp
  last := by
    rw [min_self, le_div_iff₀ (by positivity)]
    linarith
  step i hi := by
    rw [min_eq_left (show i + 1 ≤ m from hi), min_eq_left hi.le, pow_succ]
    ring
  weight x := by
    simp only [dyadicGrid, FiniteLaw.uniformOn, mem_univ, ite_true, card_univ,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [← sq, mul_inv_cancel₀ (by positivity)]
  cover q hq hq' := by
    obtain ⟨j, hj, hj'⟩ := dyadic_tangent hn hm hq hq'
    exact ⟨_, hj, hj', fun i => ⟨(⟨min i m, by omega⟩, j), rfl, rfl⟩⟩

end Cerny.Phase
