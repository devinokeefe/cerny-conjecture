module

public import Cerny.PhasePrior

/-!
# Independent interpolation. Deterministic training groups

At each step choose one group with small expected defect and small
aggregate failure on the currently uncovered labels. Each selected
group is fixed before sampling the final test.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Finset

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

theorem thicken (f : Ω → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ b ≤ c ∧ ∀ i, f i ≤ 2*c → f i ≤ 2*b := by
  let T := univ.filter (fun i => 2*b < f i)
  by_cases h : T.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_min_image T f h
    have hh : 2*b < f i := (mem_filter.mp hi).2
    refine ⟨(2*b+f i)/4, by linarith, by linarith, ?_⟩
    intro j hj
    by_contra! hj'
    have := hm j (mem_filter.mpr ⟨mem_univ _, hj'⟩)
    linarith
  exact ⟨b+1, by linarith, by linarith,
    fun i _ => le_of_not_gt fun hh => h ⟨i,mem_filter.mpr ⟨mem_univ _, hh⟩⟩⟩

theorem training {δ η M : ℝ}
    (d : FiniteLaw Ω) (p : ι → Ω → ℝ) (cost : Ω → ℝ)
    (hc : ∀ i, 0 ≤ cost i) (hp : ∀ x i, 0 ≤ p x i)
    (h₀ : 0 ≤ δ) (hη : 0 < η) (hcost : d.mean cost ≤ M)
    (hsmall : ∀ x, d.mean (p x) ≤ δ)
    (r : ℕ) (hfit : (3*δ/η)^r * Fintype.card ι < 1) :
    ∃ g : Fin r → Ω, ∃ s : ι → Fin r, (∀ j, cost (g j) ≤ 2*M) ∧
      ∀ x, p x (g (s x)) ≤ η := by
  classical
  let k := 3*δ/η
  have hk : 0 ≤ k := by unfold k; positivity
  have step (S : Finset ι) :
      ∃ i, cost i ≤ 2*M ∧ ((S.filter fun x => η < p x i).card:ℝ) ≤ k*S.card := by
    let f := fun i => ∑ x ∈ S, p x i
    have h₁ : 0 ≤ M := (d.mean_nonneg hc).trans hcost
    have h₂ : d.mean f ≤ S.card*δ := by
      rw [show d.mean f = ∑ x ∈ S, d.mean (p x) from d.mean_sum S p]
      apply (sum_le_sum fun x _ => hsmall x).trans_eq
      rw [sum_const,nsmul_eq_mul]
    obtain ⟨c,cpos,cc,ct⟩ := thicken cost M h₁
    obtain ⟨b,bpos,bb,bt⟩ := thicken f (S.card*δ) (by positivity)
    obtain ⟨i,hi,hi'⟩ := Phase.select_pair d cost f cpos bpos hc
      (fun i => sum_nonneg (fun x _ => hp x i)) (hcost.trans cc) (h₂.trans bb)
    refine ⟨i,ct i hi,?_⟩
    let T := S.filter fun x => η < p x i
    have ht : T.card*η ≤ f i := by
      rw [← nsmul_eq_mul,← sum_const]
      apply (sum_le_sum (s:=T) (fun x hx => (show η < p x i from (mem_filter.mp hx).2).le)).trans
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hp x i)
    unfold k
    rw [div_mul_eq_mul_div,le_div_iff₀ hη]
    change T.card * η ≤ _
    linarith only [ht,bt i hi', mul_nonneg (Nat.cast_nonneg S.card) h₀]
  have iterate (m : ℕ) (S : Finset ι) (h : k^m * S.card < 1) :
      ∃ g : Fin m → Ω, (∀ j, cost (g j) ≤ 2*M) ∧
        ∀ x ∈ S, ∃ j, p x (g j) ≤ η := by
    induction m generalizing S with
    | zero =>
      rw [pow_zero,one_mul] at h
      have he : S = ∅ := card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast h))
      exact ⟨Fin.elim0,fun j => Fin.elim0 j,by simp [he]⟩
    | succ m ih =>
      obtain ⟨i,hi,ht⟩ := step S
      let T := S.filter fun x => η < p x i
      have hs : k^m * T.card < 1 := by
        apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (pow_nonneg hk _))
        rwa [← mul_assoc, ← pow_succ]
      obtain ⟨g,hg,hu⟩ := ih T hs
      refine ⟨Fin.cons i g, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun s => ?_) j
        · simpa using hi
        · simpa using hg s
      intro x hx
      by_cases h' : p x i ≤ η
      · exact ⟨0,by simpa using h'⟩
      obtain ⟨j,hj⟩ := hu x (mem_filter.mpr ⟨hx,lt_of_not_ge h'⟩)
      exact ⟨j.succ,by simpa using hj⟩
  obtain ⟨g,hg,hu⟩ := iterate r univ (by rw [card_univ]; exact hfit)
  choose s hs using fun x => hu x (mem_univ _)
  exact ⟨g,s,hg,hs⟩

end Cerny.Model

