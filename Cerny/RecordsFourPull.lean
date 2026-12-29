module

public import Cerny.RecordsFourMedian
public import Cerny.RecordsFourCuts
public import Cerny.RecordsRatio

/-!
# Median rank. Large support at the doubled price

We pull back an optimizer by a single return. The price comparison
charges at most three losses to the missing or non-singleton origins
and the same amount to origins outside the second optimizer.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module Rowan Stat

variable {n t B d : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {G : Draw ι} {X C F S T Z : Finset (Fin n)}
    {W U : Submodule R (Fin n → R)} {τ ρ a : ℝ} {w : List ι}

def ChartStable (A : DFA ι (Fin n)) (X : Finset (Fin n)) (W : Submodule R (Fin n → R)) : Prop :=
  ∀ v, A.act X v ⊆ X → ∀ b ∈ W, push R A v b ∈ W

theorem Median.hits (m : Median W X C F τ)
    (hw : carrier W ⊆ X) (hs : ChartStable A X W)
    (hr : A.act X w ⊆ X) (hl : X.card - (A.act X w).card ≤ d) :
    C.card ≤ (A.hits F w C).card + 6*d := by
  obtain ⟨I,hi,hu⟩ := remove_bad_origins X ∅ (fun y => A.evalFrom y w)
  have hi' : I.card ≤ 2*d := by
    rw [card_empty,add_zero] at hi
    exact hi.trans (Nat.mul_le_mul_left 2 hl)
  let S := A.hits X w C \ I
  have hh : S ⊆ A.hits X w C := sdiff_subset
  have hx : S ⊆ X := fun _ hx => (A.mem_hits.mp (hh hx)).1
  have huniq (x : Fin n) (h : x ∈ S) : UniqueOrigin X (fun y => A.evalFrom y w) x :=
    (hu x (hx h) (mem_sdiff.mp h).2).1
  have him : A.act S w ⊆ C := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := A.mem_act.mp hz
    exact (A.mem_hits.mp (hh hx)).2
  have hsmall := m.omit hx (projRank_pull hw (hs _ hr) huniq him)
  have h₁ : (A.hits X w C).card - I.card ≤ S.card := le_card_sdiff _ _
  have h₂ := A.hits_return_lower X C w m.source hr
  have h₃ : (S ∩ F).card ≤ (A.hits F w C).card :=
    card_le_card (fun _ hx => A.mem_hits.mpr
      ⟨(mem_inter.mp hx).2,(A.mem_hits.mp (hh (mem_inter.mp hx).1)).2⟩)
  have h₄ := card_sdiff_add_card_inter S F
  omega

theorem Median.missing (m : Median W X C F τ) (g : Route A X G B d ρ)
    (hw : carrier W ⊆ X) (hs : ChartStable A X W) :
    ((X \ F).card:ℝ) ≤ 2*((X.card:ℝ)*ρ + 8*d) := by
  have hm := g.positive
  have hh : (C.card:ℝ) ≤ G.law.mean
      (fun i => ((A.hits F (G.word i) C).card:ℝ)) + 6*d := by
    rw [← G.law.mean_const (6*(d:ℝ)), ← G.law.mean_add]
    apply G.law.le_mean
    intro i
    exact_mod_cast m.hits hw hs (g.returns i) (g.loss i)
  have ht := hh.trans (add_le_add (g.hits F C) le_rfl)
  have hv : (F.card:ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card m.target)
  have hs' : (X.card:ℝ) < 2*C.card := by exact_mod_cast m.large
  have h₁ := mul_le_mul_of_nonneg_right hv (mul_nonneg g.nonneg hm.le)
  have h₂ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) d)
  have h₃ := mul_le_mul_of_nonneg_right hs'.le (sub_nonneg.mpr hv)
  field_simp at ht
  rw [card_sdiff_of_subset m.target,Nat.cast_sub (card_le_card m.target)]
  apply le_of_mul_le_mul_right _ hm
  linarith only [ht,h₁,h₂,h₃]

end Cerny.Four

