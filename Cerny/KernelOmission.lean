module

public import Cerny.KernelCover

/-! # Common selector. Covering is incompatible with a sparse loss

A fresh mixer after a prescribed return spreads its omissions across
the chart. Only nonsingleton mixer inputs need to be removed. -/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

variable {B d : ℕ} {ρ : ℝ} {G : Draw ι}

theorem spread_omissions (g : Route A Y G B d ρ) (hi : A.act Y w ⊆ Y)
    (hh : ∀ i, Z ⊆ A.act Y (w ++ G.word i)) :
    ((Y \ A.act Y w).card : ℝ) ≤
      (Y \ A.act Y w).card * (ρ + (2*d + ((Y \ Z).card : ℝ))/Y.card) + 2*d := by
  let U := Y \ A.act Y w
  have h₀ (i) : (U.card : ℝ) ≤ (A.hits U (G.word i) (Y \ Z)).card + 2*(d:ℝ) := by
    obtain ⟨I,hi',hu⟩ := remove_bad_origins Y ∅ (fun y => A.evalFrom y (G.word i))
    have hI : I.card ≤ 2*d := by
      rw [card_empty, add_zero] at hi'
      exact hi'.trans (Nat.mul_le_mul_left 2 (g.loss i))
    have hsub : U ⊆ A.hits U (G.word i) (Y \ Z) ∪ I := by
      intro x hx
      by_cases h : x ∈ I
      · exact mem_union_right _ h
      obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
      refine mem_union_left _ (A.mem_hits.mpr ⟨hx,mem_sdiff.mpr
        ⟨g.returns i (A.mem_act.mpr ⟨x,hx',rfl⟩),?_⟩⟩)
      intro hz
      have he := hh i hz
      rw [A.act_append] at he
      obtain ⟨y,hy,he⟩ := A.mem_act.mp he
      exact hn ((hu x hx' h).1 y (hi hy) he ▸ hy)
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl hI))
  have h₁ := G.law.le_mean h₀
  rw [G.law.mean_add,G.law.mean_const] at h₁
  exact h₁.trans (add_le_add (g.hits U (Y \ Z)) le_rfl)

theorem many_small (g : Route A Y G B d ρ) (hi : A.act Y w ⊆ Y)
    (ht : ρ ≤ 1/8) (hd : 8*d < Y.card - (A.act Y w).card)
    (hc : ∀ i, (Y \ active A Y D).card +
        2*(Y.card - (A.act Y (w ++ G.word i)).card) ≤ M) :
    (Y.card:ℝ)/4 ≤ (Marker.small Y (eval A Y D) M).card := by
  let V := wide A Y D M
  have hsub (i) : V ⊆ A.act Y (w ++ G.word i) := by
    apply covered _ (hc i)
    rw [A.act_append]
    exact (A.act_mono hi _).trans (g.returns i)
  have hh := spread_omissions g hi hsub
  have hve : Y \ V = Marker.small Y (eval A Y D) M := by
    rw [show V = _ from wide_eq]
    ext x
    simp only [mem_sdiff, Marker.small, mem_filter]
    tauto
  rw [hve,card_sdiff_of_subset hi] at hh
  have hd' : 8*(d:ℝ) < (↑(Y.card-(A.act Y w).card):ℝ) := by exact_mod_cast hd
  have hh' : (↑(Y.card-(A.act Y w).card):ℝ) ≤ Y.card := Nat.cast_le.mpr (Nat.sub_le _ _)
  by_contra! h
  have hlu : (2*d + ((Marker.small Y (eval A Y D) M).card : ℝ))/Y.card ≤ 1/2 := by
    rw [div_le_iff₀ g.positive]
    linarith only [hd',hh',h]
  have hu := mul_le_mul_of_nonneg_left (add_le_add ht hlu)
    (Nat.cast_nonneg (α := ℝ) (Y.card-(A.act Y w).card))
  linarith only [hh, hd', hu, Nat.cast_nonneg (α := ℝ) d]

end Cerny.Kernel
