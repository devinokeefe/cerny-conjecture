module

public import Cerny.FanFar
public import Mathlib.Tactic.Linarith

/-!
# G. Growth by short translates

A pair crossing a level cut places an entire injective translate
between two adjacent levels. Apply the short-column congruence lemma.
-/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Finset

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {U : Finset (Fin n)}
  {β δ R : ℝ} {x : Fin n} {f : Fin n → ℝ}

def level (f : Fin n → ℝ) (r : ℝ) : Finset (Fin n) := univ.filter (fun z => f z ≤ r)

@[simp] theorem mem_level {y : Fin n} {r : ℝ} : y ∈ level f r ↔ f y ≤ r := by
  simp [level]

theorem level_mono {a b : ℝ} (h : a ≤ b) : level f a ⊆ level f b :=
  fun _ hi => mem_level.mpr ((mem_level.mp hi).trans h)

theorem layer (hc : A.LargeCongruences β) (hU : 1 < U.card)
    (hin : A.Protected U n) (hf : f x = 0)
    (h : ∀ w : List ι, w.length ≤ n → ∀ i ∈ U, ∀ j ∈ U,
      f (A.evalFrom i w) ≤ f (A.evalFrom j w) + δ)
    (hr : 0 ≤ R) (hd : 0 ≤ δ) (hs : ((level f (R + δ)).card : ℝ) < β * n) :
    (level f R).card + U.card ≤ (level f (R + δ + δ)).card := by
  obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp hU
  have hcut : ¬ ∀ v : List ι, v.length < Fintype.card (Fin n) →
      (A.evalFrom a v ∈ level f (R + δ) ↔ A.evalFrom b v ∈ level f (R + δ)) := by
    intro hbad
    have hL := Fan.cut_large hc hne
      (S := level f (R + δ)) ⟨x, mem_level.mpr (hf.le.trans (add_nonneg hr hd))⟩ hbad
    rw [Fintype.card_fin] at hL
    exact hs.not_ge hL
  rw [not_forall] at hcut
  obtain ⟨v, hv⟩ := hcut
  obtain ⟨hv, he⟩ := not_imp.mp hv
  rw [Fintype.card_fin] at hv
  obtain ⟨i, hi, j, hj, hle, hgt⟩ :
      ∃ i ∈ U, ∃ j ∈ U, f (A.evalFrom i v) ≤ R + δ ∧ R + δ < f (A.evalFrom j v) := by
    simp only [mem_level] at he
    by_cases h₁ : f (A.evalFrom a v) ≤ R + δ
    · exact ⟨a, ha, b, hb, h₁, lt_of_not_ge (fun h₂ => he (iff_of_true h₁ h₂))⟩
    · have h₂ : f (A.evalFrom b v) ≤ R + δ := by
        by_contra h₂
        exact he (iff_of_false h₁ h₂)
      exact ⟨b, hb, a, ha, h₂, lt_of_not_ge h₁⟩
  have hdis : Disjoint (level f R) (A.act U v) := by
    refine disjoint_left.mpr ?_
    intro y hy hv'
    obtain ⟨k, hk, rfl⟩ := (A.mem_act.mp hv')
    have hstrict := hgt.trans_le (h v hv.le j hj k hk)
    exact (lt_of_add_lt_add_right hstrict).not_ge (mem_level.mp hy)
  have hsub : level f R ∪ A.act U v ⊆ level f (R + δ + δ) := by
    refine union_subset (level_mono (by linarith only [hd])) ?_
    intro y hv'
    obtain ⟨k, hk, rfl⟩ := (A.mem_act.mp hv')
    exact mem_level.mpr ((h v hv.le k hk i hi).trans (add_le_add_left hle _))
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis, (A.card_act_eq_iff U v).mpr (hin v hv.le)] at hcard
  exact hcard

theorem level_growth (hc : A.LargeCongruences β) (hU : 1 < U.card)
    (hin : A.Protected U n) (hf : f x = 0)
    (h : ∀ w : List ι, w.length ≤ n → ∀ i ∈ U, ∀ j ∈ U,
      f (A.evalFrom i w) ≤ f (A.evalFrom j w) + δ)
    (hd : 0 ≤ δ) (hs : ((level f R).card : ℝ) < β * n)
    {t : ℕ} (ht : (t : ℝ) * (2 * δ) ≤ R) :
    t * U.card ≤ (level f R).card := by
  induction t generalizing R with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ] at ht
    let r : ℝ := (t : ℝ) * (2 * δ)
    have ht' : r + δ + δ ≤ R := by unfold r; linarith only [ht]
    have small {a : ℝ} (ha : a ≤ R) : ((level f a).card : ℝ) < β * n :=
      (Nat.cast_le.mpr (card_le_card (level_mono ha))).trans_lt hs
    rw [Nat.succ_mul]
    have hr : 0 ≤ r := by unfold r; positivity
    exact (Nat.add_le_add (ih (small (a := r) (by linarith only [ht', hd])) le_rfl) (le_refl U.card)).trans
      ((layer hc hU hin hf h hr hd (small (by linarith))).trans (card_le_card (level_mono ht')))

end Cerny.Marker
