module

public import Cerny.RecordsSink
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Part 1.2. Quotient and class-size estimates

Reset the quotient, route its output to any chosen class, then use at most
one unordered-pair merger per excess state of that class. The inequality
holds for every class, including singleton classes.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} (A : DFA α σ)

/-- Complete transition automaton induced on congruence classes. -/
def factorDFA (r : Setoid σ) (hr : A.IsCongruence r) : DFA α (Quotient r) where
  step q a := Quotient.map (fun x => A.step x a) (fun x y h => hr x y h a) q
  start := Quotient.mk r A.start
  accept := ∅

theorem factorDFA_eval (r : Setoid σ) (hr : A.IsCongruence r) (x : σ) (w : List α) :
    (A.factorDFA r hr).evalFrom (Quotient.mk r x) w = Quotient.mk r (A.evalFrom x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (A.step x a)

theorem factorDFA_strong (r : Setoid σ) (hr : A.IsCongruence r) (h : A.StronglyConnected) :
    (A.factorDFA r hr).StronglyConnected := by
  intro x y
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      obtain ⟨w, hw⟩ := h x y
      exact ⟨w, by rw [factorDFA_eval, hw]⟩

theorem factorDFA_sync (r : Setoid σ) (hr : A.IsCongruence r) (h : A.Synchronizing) :
    (A.factorDFA r hr).Synchronizing := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  intro x y
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y => rw [factorDFA_eval, factorDFA_eval, hw x y]

variable [Fintype σ]
open scoped Classical

theorem card_factor_lt (r : Setoid σ) (hne : r ≠ ⊥) :
    Fintype.card (Quotient r) < Fintype.card σ := by
  apply Fintype.card_lt_of_surjective_not_injective (Quotient.mk r)
    (by intro q; induction q using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
  intro hi
  apply hne
  apply Setoid.ext
  intro x y
  change r x y ↔ x = y
  exact ⟨fun h => hi (Quotient.sound h), by rintro rfl; exact r.refl' _⟩

theorem card_factor_mul_le (r : Setoid σ) (k : ℕ)
    (h : ∀ x, k ≤ Fintype.card {y : σ // r x y}) :
    Fintype.card (Quotient r) * k ≤ Fintype.card σ := by
  let f := Quotient.mk r
  have hsize (q : Quotient r) :
      k ≤ (Finset.univ.filter (fun y => f y = q)).card := by
    induction q using Quotient.ind with
    | _ x =>
      have he (y : σ) : f y = Quotient.mk r x ↔ r x y :=
        ⟨fun h' => r.symm' (Quotient.exact h'), fun h' => Quotient.sound (r.symm' h')⟩
      simpa only [Fintype.card_subtype, he] using h x
  calc
    Fintype.card (Quotient r) * k = ∑ _q : Quotient r, k := by simp
    _ ≤ ∑ q : Quotient r, (Finset.univ.filter (fun y => f y = q)).card :=
      Finset.sum_le_sum (fun q _ => hsize q)
    _ = Fintype.card σ := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.card_univ]

theorem resetThreshold_le_factor (r : Setoid σ) (hr : A.IsCongruence r)
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (x : σ) :
    A.resetThreshold ≤ (A.factorDFA r hr).resetThreshold +
      (Fintype.card (Quotient r) - 1) +
      (Fintype.card {y : σ // r x y} - 1) * (Fintype.card σ).choose 2 := by
  let B := A.factorDFA r hr
  obtain ⟨u, hu, hlu⟩ := B.exists_shortest_reset (A.factorDFA_sync r hr hs)
  obtain ⟨v, hv, hlv⟩ := (A.factorDFA_strong r hr hc).short_route
    (B.evalFrom B.start u) (Quotient.mk r x)
  have hall (y : σ) : r x (A.evalFrom y (u ++ v)) := by
    apply Quotient.exact
    rw [← factorDFA_eval A r hr y, evalFrom_of_append, hu _ B.start]
    exact hv.symm
  have hsubset : A.fullImage (u ++ v) ⊆ Finset.univ.filter (fun y => r x y) := by
    intro z hz
    obtain ⟨y, rfl⟩ := A.mem_fullImage.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall y⟩
  have hcard : A.rank (u ++ v) ≤ Fintype.card {y : σ // r x y} := by
    rw [Fintype.card_subtype]
    exact Finset.card_le_card hsubset
  apply (A.resetThreshold_le_rank hs (u ++ v)).trans
  rw [List.length_append, hlu]
  exact Nat.add_le_add (Nat.add_le_add le_rfl hlv)
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hcard 1))

end DFA
