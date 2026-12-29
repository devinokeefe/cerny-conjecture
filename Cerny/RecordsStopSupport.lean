module

public import Cerny.RecordsStopRoute
public import Cerny.CorrectionTransport

/-!
# Stopped product. The support alternative below exponent two

A set of labels that survives every singleton return has either small
size or small complement. The argument works also for a union of
supports whose witnesses use different tests or size cutoffs.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

def Survives (A : DFA ι (Fin n)) (Y V : Finset (Fin n)) : Prop :=
  ∀ w : List ι, A.act Y w ⊆ Y → ∀ x ∈ V,
    UniqueOrigin Y (fun y => A.evalFrom y w) x → A.evalFrom x w ∈ V

namespace Route

variable (g : Route A Y G B d ρ)
include g

theorem hits_lower (hv : V ⊆ Y) (hs : Survives A Y V) :
    (V.card : ℝ) ≤ G.law.mean (fun i => ((A.hits V (G.word i) V).card : ℝ)) + 2 * d := by
  rw [← G.law.mean_const (2 * (d : ℝ)), ← G.law.mean_add]
  apply G.law.le_mean
  intro i
  obtain ⟨I, hi, hgood⟩ := remove_bad_origins Y ∅ (fun x => A.evalFrom x (G.word i))
  have he : I.card ≤ 2 * d := by
    simpa only [Finset.card_empty, add_zero] using
      hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (g.loss i)) 0)
  have hc : V ⊆ A.hits V (G.word i) V ∪ I := by
    intro x hx
    by_cases h : x ∈ I
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (A.mem_hits.mpr
      ⟨hx, hs _ (g.returns i) x hx (hgood x (hv hx) h).1⟩)
  exact_mod_cast (Finset.card_le_card hc).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl he))

theorem support_product (hv : V ⊆ Y) (hs : Survives A Y V) :
    (V.card : ℝ) * (Y.card - (V.card : ℝ)) ≤ (Y.card * ρ + 4 * d) * Y.card := by
  have hm := g.positive
  have ht := (g.hits_lower hv hs).trans (add_le_add (g.hits V V) le_rfl)
  have hv' : (V.card : ℝ) ≤ Y.card := Nat.cast_le.mpr (Finset.card_le_card hv)
  have h₁ := mul_le_mul_of_nonneg_right hv' (mul_nonneg g.nonneg hm.le)
  have h₂ := mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg (α := ℝ) d)
  field_simp at ht
  linarith only [ht, h₁, h₂]

theorem alternative (hv : V ⊆ Y) (hs : Survives A Y V) :
    (V.card : ℝ) ≤ 2 * (Y.card * ρ + 4 * d) ∨
      ((Y \ V).card : ℝ) ≤ 2 * (Y.card * ρ + 4 * d) := by
  have hm := g.positive
  have ht := g.support_product hv hs
  have hc : 0 ≤ (Y.card : ℝ) - V.card :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card hv))
  rcases le_total (V.card : ℝ) ((Y.card : ℝ) - V.card) with h|h
  · left
    apply le_of_mul_le_mul_right _ hm
    linarith only [ht, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) V.card)]
  · right
    rw [Finset.card_sdiff_of_subset hv, Nat.cast_sub (Finset.card_le_card hv)]
    apply le_of_mul_le_mul_right _ hm
    linarith only [ht, mul_le_mul_of_nonneg_left h hc]

end Route

def possible (Y : Finset (Fin n)) (P : (Fin n → ℝ) → Prop) : Finset (Fin n) := by
  classical
  exact Y.filter fun x => ∃ r, P r ∧ rowSupport r ⊆ Y ∧ r x ≠ 0

variable {P : (Fin n → ℝ) → Prop}

theorem mem_possible {x : Fin n} :
    x ∈ possible Y P ↔ x ∈ Y ∧ ∃ r, P r ∧ rowSupport r ⊆ Y ∧ r x ≠ 0 := by
  classical
  exact Finset.mem_filter

theorem possible_subset (Y : Finset (Fin n)) (P : (Fin n → ℝ) → Prop) :
    possible Y P ⊆ Y := fun _ hx => (mem_possible.mp hx).1

theorem possible_survives (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (hinv : ∀ r, P r → ∀ w, P (A.pushRow w r)) : Survives A Y (possible Y P) := by
  intro w hw x hx hu
  obtain ⟨hy, r, hr, hsub, he⟩ := mem_possible.mp hx
  exact mem_possible.mpr ⟨hw (A.mem_act.mpr ⟨x, hy, rfl⟩), A.pushRow w r,
    hinv r hr w, (pushRow_support (A := A) w hsub).trans hw, by
      rw [pushRow_at_unique hsub hu]; exact he⟩

end Cerny.Rowan
