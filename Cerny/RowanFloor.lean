module

public import Cerny.RowanMarks
public import Cerny.RowanEntropy

/-!
# Rowan (2), (4) and (5). One fresh draw

Conditional on the current suffix, a coordinate is a fixed test on the
fresh mixer output. Comparing each one-point law to the same reference
gives the drift and also controls the counting error on a marked label.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.Floor

open Finset Stat

variable {ι : Type*} {n C : ℕ} {A : DFA ι (Fin n)}
    {Y U : Finset (Fin n)} {G : Draw ι} {p : Fin n → ℝ}
    {c D ρ : ℝ} (f : Floor A Y U G p C c D ρ)

include f

theorem nonneg (x : Fin n) : 0 ≤ p x := by
  by_cases hx : x ∈ U
  · exact f.positive.le.trans (f.floor x hx)
  · exact (f.outside x hx).ge

theorem row_nonneg (w : List ι) (x : Fin n) : 0 ≤ A.pushRow w p x := by
  rw [A.pushRow_apply]
  apply sum_nonneg
  intro i _
  split
  · exact f.nonneg _
  · exact le_rfl

theorem row_upper (w : List ι) (x : Fin n) : A.pushRow w p x ≤ n := by
  apply (single_le_sum (fun i _ => f.row_nonneg w i) (mem_univ x)).trans
  rw [A.pushRow_sum, f.mass]
  exact Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin n))

theorem row_floor (w : List ι) (x : Fin n) (hx : 0 < A.pushRow w p x) :
    c ≤ A.pushRow w p x := by
  rw [A.pushRow_apply, ← sum_filter] at hx ⊢
  have he : ∃ y ∈ univ.filter (fun y => A.evalFrom y w = x), 0 < p y := by
    by_contra! h
    exact hx.not_ge (sum_nonpos h)
  obtain ⟨y, hy, hp⟩ := he
  have hu : y ∈ U := by
    by_contra hn
    exact hp.ne' (f.outside y hn)
  exact (f.floor y hu).trans (single_le_sum (fun i _ => f.nonneg i) hy)

theorem event (q : Fin n → Prop) (x : Fin n) :
    |G.law.prob (fun i => q (A.evalFrom x (G.word i))) -
      (∑ y, p y * flag (q y)) / Y.card| ≤ ρ := by
  let μ := A.wordLaw G.law G.word (FiniteLaw.uniformOn Y f.nonempty)
  let b := fun y => flag (q y)
  have he : (∑ y, p y * flag (q y)) / Y.card = μ.mean b := by
    rw [div_eq_iff (Nat.cast_pos.mpr (card_pos.mpr f.nonempty) : 0 < (Y.card:ℝ)).ne',
      mul_comm (μ.mean b), FiniteLaw.mean, mul_sum]
    apply sum_congr rfl
    intro y _
    rw [← mul_assoc, show (Y.card : ℝ) * μ.wt y = p y from f.reference y]
  rw [he]
  have hb (i : Fin n) : |b i| ≤ 1 := by
    unfold b
    rw [abs_of_nonneg (flag_nonneg _)]
    exact flag_le_one _
  have hm := abs_mean_le_lone (G.law.transport (fun i => A.evalFrom x (G.word i))) μ hb
  rw [FiniteLaw.mean_transport, one_mul] at hm
  exact hm.trans (f.mix x)

omit f in
theorem row_flags (A : DFA ι (Fin n)) (p : Fin n → ℝ) (w : List ι) (x : Fin n) :
    A.pushRow w p x = ∑ y, p y * flag (A.evalFrom y w = x) := by
  rw [A.pushRow_apply]
  apply sum_congr rfl
  intro y _
  by_cases he : A.evalFrom y w = x <;> simp [he]

theorem fresh (w : List ι) (x y : Fin n) :
    |G.law.prob (fun i => A.evalFrom x (G.word i ++ w) = y) -
      A.pushRow w p y / Y.card| ≤ ρ := by
  simp only [DFA.evalFrom_of_append, row_flags]
  exact f.event (fun z => A.evalFrom z w = y) x

theorem drift (w : List ι) (y : Fin n) :
    |G.law.mean (fun i => A.pushRow (G.word i ++ w) p y) -
      A.pushRow w p y| ≤ Y.card * ρ := by
  let b := A.pushRow w p y / Y.card
  have he : A.pushRow w p y = ∑ x, p x * b := by
    rw [← sum_mul, f.mass]
    unfold b
    exact (mul_div_cancel₀ _ (Nat.cast_pos.mpr (card_pos.mpr f.nonempty) :
      0 < (Y.card : ℝ)).ne').symm
  rw [he]
  simp_rw [row_flags A p (G.word _ ++ w)]
  rw [G.law.mean_sum univ (fun x i => p x * flag (A.evalFrom x (G.word i ++ w) = y)),
    ← sum_sub_distrib, ← f.mass, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [G.law.mul_mean, ← mul_sub, abs_mul, abs_of_nonneg (f.nonneg x)]
  exact mul_le_mul_of_nonneg_left (f.fresh w x y) (f.nonneg _)

end Cerny.Rowan.Floor
