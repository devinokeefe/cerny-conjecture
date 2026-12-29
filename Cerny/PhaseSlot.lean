module

public import Cerny.PhaseRare
public import Cerny.PhaseTails

/-!
# B.4. Varying one slot

The compared outputs are sums of a column over the two transported sets.
The column, initial set and final transport may depend on every other slot.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Sampling

open Finset Real

variable {Q I : Type*} [Fintype Q] [Fintype I] [DecidableEq Q] [DecidableEq I]
    {K A δ L : ℝ} {F : Finset (Q → Q)}

def weight (U : Finset Q) (v : Q → Q) (J : Q → ℝ) (i y : Q) : ℝ :=
  if i ∈ U then J (v y) else 0

lemma observable_weight {U : Finset Q} {v f : Q → Q} (J : Q → ℝ)
    (h : Set.InjOn (v ∘ f) U) :
    observable (weight U v J) f = ∑ y ∈ U.image (v ∘ f), J y := by
  rw [sum_image h]
  unfold observable weight
  rw [← sum_filter]
  simp

lemma energy_weight {U : Finset Q} {v : Q → Q} {J : Q → ℝ}
    (h : ∀ f ∈ F, Set.InjOn (v ∘ f) U) (hJ : ∑ y, J y ^ 2 ≤ A) :
    EnergyBound F (weight U v J) A := by
  intro f hf
  have he := observable_weight (fun y => J y ^ 2) (h f hf)
  apply le_trans _ hJ
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (U.image (v ∘ f))) (fun y _ _ => sq_nonneg (J y)))
  rw [← he]
  apply le_of_eq
  unfold observable weight
  exact sum_congr rfl fun i _ => by split <;> simp

/-- The pair of values to be compared is this pair of transported
observables at a slot i, conditionally on the other samples. -/
def Varies (ρ : Equiv.Perm F) (i : I) (A : ℝ)
    (a b : (I → F) → ℝ) : Prop :=
  ∀ s : F → I → F, (∀ x, s x i = x) →
    (∀ x y j, j ≠ i → s x j = s y j) →
    ∃ (U : Finset Q) (v : Q → Q) (J : Q → ℝ),
      (∀ f ∈ F, Set.InjOn (v ∘ f) U) ∧ (∑ y, J y ^ 2 ≤ A) ∧
      ∀ x, a (s x) = ∑ y ∈ U.image (v ∘ x.val), J y ∧
           b (s x) = ∑ y ∈ U.image (v ∘ (ρ x).val), J y

/-- B.4.25. Single-slot comparison, with arbitrary dependence of the
observable on all the unvaried slots. -/
theorem Stable.slot {ρ : Equiv.Perm F} {i : I} {a b : (I → F) → ℝ}
    (h : Stable K F) (hK : 0 ≤ K) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hgap : 4 * K * A * (1 + L) < δ ^ 2)
    (hv : Varies ρ i A a b) :
    Rare (fun s => 2 * δ < |a s - b s|) (4 * exp (-L)) := by
  apply Rare.by_slot i
  intro s hs hh
  obtain ⟨U, v, J, hi, hJ, he⟩ := hv s hs hh
  unfold Rare
  apply le_trans _ (h.pair_tail hK (energy_weight hi hJ) hA hδ hgap ρ)
  exact sum_le_sum fun x _ => by
    dsimp only
    rw [(he x).1, (he x).2, observable_weight J (hi x.val x.property),
      observable_weight J (hi (ρ x).val (ρ x).property)]

/-- B.4.26. Any finite menu of such comparisons can be tested
simultaneously before the schedule is chosen. -/
theorem Stable.menu {T : Type*} [Fintype T] {ρ : Equiv.Perm F}
    {i : T → I} {a b : T → (I → F) → ℝ}
    (h : Stable K F) (hK : 0 ≤ K) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hgap : 4 * K * A * (1 + L) < δ ^ 2)
    (hv : ∀ t, Varies ρ (i t) A (a t) (b t))
    (hcard : Fintype.card T * (4 * exp (-L)) ≤ (1 / 4 : ℝ)) :
    Rare (fun s => ¬ ∀ t, |a t s - b t s| ≤ 2 * δ) (1 / 4) := by
  have hu := Rare.union (fun t s => 2 * δ < |a t s - b t s|)
    (fun t => h.slot hK hA hδ hgap (hv t))
  exact hu.mono (by simp) hcard

end Cerny.Phase.Sampling
