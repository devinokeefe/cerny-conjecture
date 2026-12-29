module

public import Cerny.KernelClass

/-! # Ratio four. Sparse transport eliminates nonsingleton evaluations -/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan Pulse Pulse.Sequential
open scoped Classical

universe u

variable {S : Sequence.{u}} {n B d M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {R : Draw ι} {ρ ε : ℝ}

theorem rare_singletons (D : List ι) (hn : 1 ≤ (n:ℝ)) (he : 0 ≤ ε)
    (g : Route A Y R B d ρ) (ht : thinOn A Y R M ε) :
    ((wide A Y D 1).card:ℝ) ≤ 2*(2*d + ((wide A Y D M).card:ℝ) + n*ε)
      + 2*(2*d*(Real.log n+1)) := by
  choose I hI hg using fun i =>
    remove_bad_origins Y (wide A Y D M) (fun x => A.evalFrom x (R.word i))
  let p := fun x => R.law.prob (fun i => x ∈ I i)
  let f := Marker.dist A (eval A Y D) R []
  let c := localCost Y (eval A Y D) f
  have hc : ∑ x ∈ Y, c x ≤ 2*d*(Real.log n+1) := by
    have h := disagreement (A:=A) (D:=D) (w:=[]) (b:=[]) (R:=R) (d:=d) (Y:=Y)
      hn (by simpa [Draw.Returns] using g.returns) (by simpa using g.loss)
    simpa [c,f] using h
  have hp : ∑ x ∈ Y, p x ≤ 2*d + ((wide A Y D M).card:ℝ) := by
    unfold p FiniteLaw.prob
    rw [← R.law.mean_sum Y (fun x i => flag (x ∈ I i))]
    apply R.law.mean_le
    intro i
    have hh : (Y.filter fun x => x ∈ I i).card ≤ 2*d + (wide A Y D M).card :=
      (card_le_card (fun _ hx => (mem_filter.mp hx).2)).trans
        ((hI i).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (g.loss i)) _))
    have heq : ∑ x ∈ Y, flag (x ∈ I i) =
        ∑ _x ∈ Y.filter (fun x => x ∈ I i), (1:ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases h : x ∈ I i <;> simp [h]
    rw [heq,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hh
  have hsum : ∑ _x ∈ wide A Y D 1, (1:ℝ) ≤
      ∑ x ∈ Y, (2*(p x+ε) + 2*c x) := by
    have hf : ∀ x y, 0 ≤ f x y := fun _ _ => R.law.prob_nonneg _
    have pp : ∀ x, 0 ≤ p x := fun _ => R.law.prob_nonneg _
    have hsub : wide A Y D 1 ⊆ Y := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · apply sum_le_sum
      intro x hx
      refine many_classmates hx f _ (add_nonneg (pp x) he) (hf x) ?_
      exact fun y hy hne => class_test (I:=I) g.returns ht
        (fun i => hg i _ (hsub hx)) (hsub hx) hy hne
    · intro x _ _
      have hc' : 0 ≤ c x := div_nonneg (sum_nonneg fun y _ => hf x y) (by positivity)
      have := pp x
      positivity
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,← mul_sum,
    sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have hy : (Y.card:ℝ) ≤ n := by exact_mod_cast ((card_le_univ Y).trans_eq (Fintype.card_fin n))
  linarith only [hsum,hc,hp,mul_le_mul_of_nonneg_right hy he]

end Cerny.Kernel
