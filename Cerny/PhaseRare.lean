module

public import Cerny.PhaseCondition
public import Cerny.FiniteLaw
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Prod

/-!
# B.4. Exceptions and a conditioned prior

All bounds are finite counts. The data used to choose the histories
are fixed before selecting a datum against the prior on those histories.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Sampling

open Finset Real

variable {X I : Type*} [Fintype X] [Fintype I] {p q : ℝ}

def Rare (P : X → Prop) (p : ℝ) : Prop :=
  ∑ x, flag (P x) ≤ p * Fintype.card X

lemma Rare.mono {P R : X → Prop} (h : Rare P p) (hR : ∀ x, R x → P x) (hp : p ≤ q) :
    Rare R q :=
  (sum_le_sum fun x _ => flag_mono (hR x)).trans
    (h.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)))

lemma Rare.union (P : I → X → Prop) (h : ∀ i, Rare (P i) p) :
    Rare (fun x => ∃ i, P i x) (Fintype.card I * p) := by
  unfold Rare
  calc
    _ ≤ ∑ x, ∑ i, flag (P i x) := by
      apply sum_le_sum
      intro x _
      by_cases he : ∃ i, P i x
      · obtain ⟨i, hi⟩ := he
        exact (flag_mono (P := ∃ j, P j x) (fun _ => hi)).trans
          (single_le_sum (fun j _ => flag_nonneg (P j x)) (mem_univ i))
      rw [flag_of_false he]
      exact sum_nonneg fun _ _ => flag_nonneg _
    _ ≤ _ := by
      rw [sum_comm]
      simpa [mul_assoc] using sum_le_sum (s := univ) fun i _ =>
        show ∑ x, flag (P i x) ≤ p * Fintype.card X from h i

/-- B.4.23. Hold every other slot fixed, then sum over those slots.
The exceptional condition in the varying slot can depend arbitrarily
on the other entries. -/
theorem Rare.by_slot [DecidableEq I] {P : (I → X) → Prop} (i : I)
    (h : ∀ s : X → I → X, (∀ x, s x i = x) →
      (∀ x y j, j ≠ i → s x j = s y j) → Rare (fun x => P (s x)) p) :
    Rare P p := by
  let e := Equiv.funSplitAt i X
  have hs (u : {j // j ≠ i} → X) :
      ∑ x, flag (P (e.symm (x,u))) ≤ p * Fintype.card X := by
    apply h (fun x => e.symm (x,u))
    · intro x
      exact congrArg Prod.fst (e.apply_symm_apply (x,u))
    · intro x y j hj
      have hh (z : X) : e.symm (z,u) j = u ⟨j,hj⟩ :=
        congrArg (fun t => t.2 ⟨j,hj⟩) (e.apply_symm_apply (z,u))
      exact (hh x).trans (hh y).symm
  unfold Rare
  rw [← Equiv.sum_comp e.symm (fun t => flag (P t)), Fintype.sum_prod_type,
    sum_comm, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  apply (sum_le_sum (s := univ) fun u _ => hs u).trans
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma count_flags (P : X → Prop) [DecidablePred P] :
    ∑ x, flag (P x) = ((univ.filter P).card : ℝ) := by
  have hf (x : X) : flag (P x) = if P x then 1 else 0 := by
    split
    · next h => exact flag_of_true h
    · next h => exact flag_of_false h
  simp_rw [hf]
  rw [← sum_filter]
  simp

lemma quarter_retained {P : X → Prop} [DecidablePred P]
    (h : Rare (fun x => ¬ P x) (1 / 4)) :
    3 * Fintype.card X ≤ 4 * (univ.filter P).card := by
  have hc := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ] at hc
  unfold Rare at h
  rw [count_flags] at h
  have h' : 4 * (univ.filter fun x => ¬ P x).card ≤ Fintype.card X := by
    exact_mod_cast (show 4 * ((univ.filter fun x => ¬ P x).card : ℝ) ≤ Fintype.card X by
      linarith)
  omega

/-- Intersection with a fixed successful set retains at least half the samples. -/
lemma quarter_intersect {P : X → Prop} [DecidablePred P]
    (h : Rare (fun x => ¬ P x) (1 / 4)) (U : Finset X)
    (hu : 3 * Fintype.card X ≤ 4 * U.card) :
    ∃ good : Finset U, Fintype.card U ≤ 2 * good.card ∧ ∀ x ∈ good, P x := by
  let good := univ.filter fun x : U => P x
  refine ⟨good, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  have hc := card_filter_add_card_filter_not (s := univ) (fun x : U => P x)
  rw [card_univ, Fintype.card_coe] at hc
  have hb : ∑ x : U, flag (¬ P x) ≤ (1 / 4) * Fintype.card X := by
    rw [sum_coe_sort U (fun x => flag (¬ P x))]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun x _ _ => flag_nonneg (¬ P x))).trans h
  rw [count_flags (fun x : U => ¬ P x)] at hb
  have h' : 4 * (univ.filter fun x : U => ¬ P x).card ≤ Fintype.card X := by
    exact_mod_cast (show 4 * ((univ.filter fun x : U => ¬ P x).card : ℝ) ≤ Fintype.card X by
      linarith)
  rw [Fintype.card_coe]
  unfold good
  omega

/-- B.4.24. Histories and cuts are selected once on the public success
set P. The second success test may be different for every datum. -/
theorem conditioned_obstruction {n k : ℕ} {S Γ : Type*} {Ω : Type}
    [Fintype Ω] [Nonempty Ω] (hn : 0 < n)
    {test : Γ → S → Record n} {D R j : ℝ} (hprior : PriorEstimate test D)
    (hR : 200 ≤ R) (hj : 1 ≤ j) (hj' : j ≤ R) (hk : R ^ 40 ≤ (k : ℝ))
    (hlog : log (n + 1 : ℝ) ≤ R ^ 2) (hD : D ≤ R ^ 34)
    (P : Ω → Prop) (Q : Γ → Ω → Prop)
    (hP : Rare (fun x => ¬ P x) (1 / 4))
    (hQ : ∀ g, Rare (fun x => ¬ Q g x) (1 / 4))
    (hs : ∀ x, P x → ∃ (history : Bits k → S) (cuts : Cuts k),
      Advantage cuts (1 / (12 * j)) ∧
      ∀ g, Q g x → Decodes (fun b => test g (history b)) cuts) : False := by
  classical
  let U := univ.filter P
  have hu : 3 * Fintype.card Ω ≤ 4 * U.card := quarter_retained hP
  have : Nonempty U := by
    have hp := Fintype.card_pos (α := Ω)
    exact (card_pos.mp (show 0 < U.card by omega)).to_subtype
  choose histories cuts hcuts using fun x : U => hs x (mem_filter.mp x.property).2
  apply phase_obstruction hn histories cuts hprior hR hj hj' hk hlog hD (fun x => (hcuts x).1)
  intro g
  obtain ⟨good, hm, hg⟩ := quarter_intersect (hQ g) U hu
  exact ⟨good, hm, fun x hx => (hcuts x).2 g (hg x hx)⟩

end Cerny.Phase.Sampling
