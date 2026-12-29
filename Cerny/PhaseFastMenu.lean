module

public import Cerny.PhaseFastRoutes

/-!
# Fast pair mixing, 4. A menu of compatible commands from two endpoint costs
-/

@[expose] public section
noncomputable section

namespace Cerny.FastPair

open Finset

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] {A : DFA ι σ}
    {R : Finset σ} {s L K D : ℕ} (P : PairRoutes A s L 0 K)

omit [Fintype σ] in
theorem first_options (hr : ∀ a, P.code a ∈ R) (v : List ι) (z : σ) :
    ∃ S : Finset σ, S.card ≤ width A R v z * K ∧
      ∀ a, A.evalFrom (P.code a) v = z → a ∈ S := by
  choose U hu hm using P.prelist [] (by simp)
  let T := R.filter fun x => A.evalFrom x v = z
  refine ⟨T.biUnion U, card_biUnion_le_card_mul T U K (fun x _ => hu x), ?_⟩
  intro a ha
  exact mem_biUnion.mpr ⟨P.code a, mem_filter.mpr ⟨hr a, ha⟩, hm _ a (by simp)⟩

theorem second_options (v : List ι) (z a b : σ) :
    (P.candidates v z a b).card ≤ secondCost A v s z := by
  classical
  refine card_image_le.trans (le_min ?_ ?_)
  · exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  by_cases h : a = b
  · simp [h]
  let f := fun j => A.evalFrom b (P.command a b j)
  have hi : Function.Injective f := by simpa [f] using P.second a b h [] (by simp)
  rw [← card_image_of_injective _ hi]
  apply card_le_card
  intro y hy
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  simp only [mem_filter] at hj
  exact mem_filter.mpr ⟨mem_univ _, by
    simpa only [f, DFA.evalFrom_of_append] using hj.2.2⟩

def fee (A : DFA ι σ) (R : Finset σ) (s K : ℕ) (v : List ι) (z : σ → σ)
    (t : PairTest σ D) : ℕ :=
  K * D * (firstCost A R v s (z t.val.1) + secondCost A v s (z t.val.2.1))

/-- FP4.1. A fixed suffix v bounds the choice of commands by a sum of
costs at the two unshifted readings of the terminal map z. -/
theorem compatible (hr : ∀ a, P.code a ∈ R) (t : PairTest σ D) (z : σ → σ) (v : List ι) :
    ∃ U : Finset (List ι), U.card ≤ fee A R s K v z t ∧ (∀ u ∈ U, u.length ≤ L) ∧
      ∀ w, pairBad A t w → ∀ j, transition A (w ++ (P.branch D).step t w j ++ v) = z →
        (P.branch D).step t w j ∈ U := by
  classical
  obtain ⟨S, hs, hpre⟩ := first_options P hr v (z t.val.1)
  let C := P.candidates v (z t.val.2.1)
  let T := fun a => (t.val.2.2 a).biUnion (C a)
  let r := width A R v (z t.val.1)
  let d := secondCost A v s (z t.val.2.1)
  have ht (a : σ) : (T a).card ≤ D * d :=
    (card_biUnion_le_card_mul (t.val.2.2 a) (C a) d
      (fun b _ => second_options P v _ a b)).trans (Nat.mul_le_mul_right _ (t.property a))
  refine ⟨S.biUnion T, ?_, ?_, ?_⟩
  · apply (card_biUnion_le_card_mul S T (D * d) (fun a _ => ht a)).trans
    apply (Nat.mul_le_mul_right _ hs).trans
    change r * K * (D * d) ≤ K * D * (s * (r - 1) + d)
    calc
      _ = K * D * (r * d) := by ring
      _ ≤ K * D * (((r - 1) + 1) * d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ _ := by
        rw [add_mul, one_mul, Nat.mul_comm (r - 1)]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_left _ _)) le_rfl)
  · intro u hu
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, _, rfl⟩ := P.mem_candidates.mp hb
    exact P.cost a b j
  · intro w hw j hz
    let a := A.evalFrom t.val.1 w
    let b := A.evalFrom t.val.2.1 w
    have hab : a ≠ b := hw.1
    have h₁ : A.evalFrom (P.code a) v = z t.val.1 := by
      rw [← P.first a b hab j]
      simpa only [transition, PairRoutes.branch, DFA.evalFrom_of_append, a, b] using congrFun hz t.val.1
    have h₂ : A.evalFrom b (P.command a b j ++ v) = z t.val.2.1 := by
      simpa only [transition, PairRoutes.branch, DFA.evalFrom_of_append, a, b] using congrFun hz t.val.2.1
    exact Finset.mem_biUnion.mpr ⟨a, hpre a h₁, Finset.mem_biUnion.mpr
      ⟨b, hw.2, P.mem_candidates.mpr ⟨j, ⟨hab, h₂⟩, rfl⟩⟩⟩

/-- FP4.2. Different winning indices still give different commands.
Several of them may lead to the same terminal map. -/
theorem reverse_step (hr : ∀ a, P.code a ∈ R) (t : PairTest σ D) (z : σ → σ) (v : List ι) :
    ∃ U : Finset (List ι), (U.card : ℝ) ≤ fee A R s K v z t ∧ (∀ u ∈ U, u.length ≤ L) ∧
      ∀ w, flag ((P.branch D).bad t w) *
        (∑ i, flag (transition A (w ++ (P.branch D).step t w i ++ v) = z)) ≤
        ∑ u ∈ U, flag (transition A (w ++ u ++ v) = z) := by
  classical
  obtain ⟨U, hU, hlen, hmem⟩ := compatible P hr t z v
  refine ⟨U, Nat.cast_le.mpr hU, hlen, ?_⟩
  intro w
  change flag (pairBad A t w) * _ ≤ _
  by_cases hb : pairBad A t w
  · rw [flag_of_true hb, one_mul]
    let F := (P.branch D).step t w
    let f := fun u => flag (transition A (w ++ u ++ v) = z)
    let S := univ.filter fun j => transition A (w ++ F j ++ v) = z
    have hF : Function.Injective F := by
      intro i j hij
      apply P.second _ _ hb.1 [] (by simp)
      change A.evalFrom _ (F i ++ []) = A.evalFrom _ (F j ++ [])
      rw [hij]
    have hS : S.image F ⊆ U := by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
      exact hmem _ hb _ (mem_filter.mp hj).2
    change (∑ j, f (F j)) ≤ ∑ u ∈ U, f u
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hS (f := f) (fun u _ _ => flag_nonneg _))
    rw [sum_image hF.injOn]
    exact (sum_subset (subset_univ S) (fun j hj hj' =>
      flag_of_false (fun he => hj' (mem_filter.mpr ⟨hj, he⟩)))).symm.le
  rw [flag_of_false hb, zero_mul]
  exact sum_nonneg fun _ _ => flag_nonneg _

end Cerny.FastPair
