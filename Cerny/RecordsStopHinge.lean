module

public import Cerny.RecordsStopExcess

/-!
# Stopped product. A two-sided hinge for the stationary terminal

For the retained-reading test a flat interval suffices. At each of
the other labels Jensen and the unit Lipschitz bound control how
much of the objective a fresh return could lose there.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

def deviation (δ x : ℝ) : ℝ := max (|x - 1| - δ) 0

theorem deviation_nonneg (δ x : ℝ) : 0 ≤ deviation δ x := le_max_right _ _

theorem deviation_le {δ x : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) (hx : 0 ≤ x) :
    deviation δ x ≤ (1 - δ) * (1 - x) + 2 * max (x - 1) 0 := by
  rcases le_total x 1 with h|h
  · rw [deviation, abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h)]
    apply max_le
    · linarith only [mul_nonneg hd hx]
    · simpa only [mul_zero, add_zero] using
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)
  · rw [deviation, abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h)]
    have ht := mul_nonneg hd (sub_nonneg.mpr h)
    apply max_le <;> linarith only [ht, h, hd]

theorem deviation_mean {Ω : Type*} [Fintype Ω] (q : FiniteLaw Ω)
    (δ : ℝ) (f : Ω → ℝ) :
    deviation δ (q.mean f) ≤ q.mean (fun i => deviation δ (f i)) := by
  apply max_le _ (q.mean_nonneg (fun _ => deviation_nonneg _ _))
  have hl := q.mean_mono (fun i => le_max_left (|f i - 1| - δ) 0)
  rw [FiniteLaw.mean_sub, FiniteLaw.mean_const] at hl
  have he := q.abs_mean_le (fun i => f i - 1)
  rw [FiniteLaw.mean_sub, FiniteLaw.mean_const] at he
  apply le_trans _ hl
  linarith only [he]

theorem deviation_lipschitz (δ x y : ℝ) :
    deviation δ x ≤ deviation δ y + |x - y| := by
  apply max_le _ (add_nonneg (deviation_nonneg _ _) (abs_nonneg _))
  unfold deviation
  linarith only [abs_sub_le x y 1, le_max_left (|y-1|-δ) 0]

variable {p : Fin n → ℝ} {δ p₀ r ε : ℝ}

def score (A : DFA ι (Fin n)) (δ : ℝ) (p : Fin n → ℝ) (w : List ι) :=
  ∑ y, deviation δ (A.pushRow w p y)

theorem score_le (hd : 0 ≤ δ) (hu : δ ≤ 1) (hn : ∀ x, 0 ≤ p x)
    (hm : ∑ x, p x = r) (he : Excess A p B 1 p₀ ε) (w : List ι) :
    score A δ p w ≤ (1 - δ) * (n - r) + 2 * (p₀ * (w.length + (B : ℝ)) + ε) := by
  apply (Finset.sum_le_sum (fun x _ => deviation_le hd hu (push_nonneg A hn w x))).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    A.pushRow_sum, hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (he _) (by norm_num))

theorem score_ge (A : DFA ι (Fin n)) (δ : ℝ) (p : Fin n → ℝ) (w : List ι) :
    (1 - δ) * ((n : ℝ) - A.rank w) ≤ score A δ p w := by
  have hs (y : Fin n) : (1 - δ) * (1 - setRow (A.fullImage w) y) ≤
      deviation δ (A.pushRow w p y) := by
    by_cases h : y ∈ A.fullImage w
    · rw [setRow, ite_eq_left h, sub_self, mul_zero]
      exact deviation_nonneg _ _
    · rw [setRow, ite_eq_right h, sub_zero, mul_one, push_zero A h,
        deviation, zero_sub, abs_neg, abs_one]
      exact le_max_left _ _
  apply le_trans _ (Finset.sum_le_sum (fun x _ => hs x))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_setRow, DFA.rank]

end Cerny.Rowan
