module

public import Cerny.RecordsStopFan

/-!
# Subquadratic mixing. One randomly targeted step

When a pair is distinct but still inside a small readout fibre,
one of at most n C commands distinguishes it with probability at
least 1/4, averaging only over the already selected future.
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

def candidates (A : DFA ι (Fin n)) (b : List ι) (C : ℕ) (x : Fin n) :=
  if (A.wordFibre b (A.evalFrom x b)).card ≤ C then
    (A.wordFibre b (A.evalFrom x b)).erase x
  else ∅

def slots (A : DFA ι (Fin n)) (b : List ι) (C : ℕ) :=
  Finset.univ.biUnion (fun x => (candidates A b C x).image (Prod.mk x))

theorem slots_bound (A : DFA ι (Fin n)) (b : List ι) (C : ℕ) :
    (slots A b C).card ≤ n*C := by
  have hc (x : Fin n) : (candidates A b C x).card ≤ C := by
    unfold candidates
    split
    · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (by assumption)
    simp
  refine (Finset.card_biUnion_le_card_mul _ _ C ?_).trans_eq ?_
  · exact fun x _ => Finset.card_image_le.trans (hc x)
  simp

theorem slot_needed {x y : Fin n} (h : charge A b C x y [] < 1) (hne : x ≠ y) :
    (x,y) ∈ slots A b C := by
  have hs : A.evalFrom x b = A.evalFrom y b := by
    by_contra hh
    apply not_le.mpr h
    exact (show 1 ≤ seen A b x y [] from by simp [seen,apart,hh]).trans
      (le_add_of_nonneg_right (flag_nonneg _))
  have hc : (A.wordFibre b (A.evalFrom x b)).card ≤ C := by
    by_contra! ht
    apply not_le.mpr h
    exact (show 1 ≤ heavy A b C x [] from by simp [heavy,Rowan.largeTargets,ht]).trans
      (le_add_of_nonneg_left (flag_nonneg _))
  apply Finset.mem_biUnion.mpr
  refine ⟨x,Finset.mem_univ _,Finset.mem_image.mpr ⟨y,?_,rfl⟩⟩
  simp [candidates,hc,hne.symm,hs.symm]

def Step (A : DFA ι (Fin n)) (b : List ι) (C : ℕ) (U W : Draw ι) : Prop :=
  ∀ x y, x ≠ y → charge A b C x y [] < 1 →
    ∀ f : List ι → ℝ, (∀ v, 0 ≤ f v) →
    (∀ v, 1/4 ≤ U.mean (fun u => seen A b x y (v ++ u)) → (n:ℝ)*C ≤ f v) →
    1 ≤ W.mean f

theorem step_exists (h : PairChoice A b H L) (hU : Through U H) (C : ℕ) :
    ∃ W : Draw ι, Through W L ∧ Step A b C U W := by
  let T := slots A b C
  by_cases ht : T.Nonempty
  · have hc (p : Fin n × Fin n) : ∃ v : List ι, v.length ≤ L ∧ (p.1 ≠ p.2 →
        1/4 ≤ U.mean (fun u => seen A b p.1 p.2 (v ++ u))) := by
      by_cases hn : p.1 = p.2
      · exact ⟨[],Nat.zero_le _,fun h => (h hn).elim⟩
      obtain ⟨v,hv,hs⟩ := h U hU _ _ hn
      exact ⟨v,hv,fun _ => hs⟩
    choose V hv hs using hc
    refine ⟨⟨Fin n × Fin n, inferInstance, FiniteLaw.uniformOn T ht, V⟩,
      hv,?_⟩
    intro x y hxy hcharge f hf he
    have hw : (x,y) ∈ T := slot_needed hcharge hxy
    have hp : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ht)
    change 1 ≤ (FiniteLaw.uniformOn T ht).mean (fun i => f (V i))
    rw [FiniteLaw.mean_uniformOn,inv_mul_eq_div,le_div_iff₀ hp,one_mul]
    have hsize : (T.card : ℝ) ≤ (n:ℝ)*C := by exact_mod_cast slots_bound A b C
    refine (hsize.trans (he (V (x,y)) (hs (x,y) hxy))).trans ?_
    exact Finset.single_le_sum (f := fun i => f (V i)) (fun i _ => hf _) hw
  refine ⟨Draw.pure [],fun _ => Nat.zero_le _,?_⟩
  intro x y hxy hc
  exact (ht ⟨(x,y),slot_needed hc hxy⟩).elim

end Cerny.Short
