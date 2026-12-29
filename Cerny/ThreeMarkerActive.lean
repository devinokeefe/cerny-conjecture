module

public import Cerny.ThreeMarkerTube

/-!
# Selector pulses (7)–(8). The active incidence bound

A fresh incoming mixer identifies the single remaining antecedent.
Changing the order of expectation charges the terminal pair bound
only for candidates in a fixed small class. There is no quadratic
dependence on the number of tested masks.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Incidence

open Finset Stat Diffuse _root_.Cerny.Triple.Tree
open scoped Classical

variable {n K B H R : ℕ} {ι : Type*} {Ω : Type} [Fintype Ω]
    {A : DFA ι (Fin n)} {Y Z T B₀ : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' : Fin n → ℝ} {e d M E : ℝ} {D h u : List ι}
    {x : Fin n} {p : FiniteLaw Ω} {C : Ω → Finset (Finset (Fin n))}

variable (a : Data A Y G ρ ρ' Z B₀ h B K e d)
    (t : Terminal A Y D ρ ρ' p C H M E e)
include a t

theorem at_terminal (he : 0 ≤ e) (hd : 0 ≤ d) (hu : A.act Y u ⊆ Y)
    (i : Ω) (x : Fin n) (R : ℕ) :
    G.law.prob (fun j => Active A Y B₀ ρ u (G.word j) (C i) x) ≤
      3*e + (Kernel.wide A Y D R).card * (d/n) +
      G.law.prob (fun j => narrow A Y D R (G.word j ++ u) (C i) x) := by
  by_cases hex : ∃ j, Active A Y B₀ ρ u (G.word j) (C i) x
  swap
  · apply le_trans _ (add_nonneg (by positivity) (G.law.prob_nonneg _))
    exact G.law.mean_le fun j => (flag_of_false (show
      ¬ Active A Y B₀ ρ u (G.word j) (C i) x from fun h => hex ⟨j,h⟩)).le
  obtain ⟨_,hx,T,ht,hy,hf,_⟩ := hex
  let S := fun j => ∃ y ∈ cell A Y u x, (cell A Y (G.word j) y).card ≠ 1
  let F := fun j => ¬ regular A Y B₀ (G.word j++u) T
  let V := fun j => ∃ y ∈ Kernel.wide A Y D R, A.evalFrom y (G.word j) ∈ A.hits Y u T
  let N := fun j => narrow A Y D R (G.word j ++ u) (C i) x
  have hs : G.law.prob (fun j => S j ∨ F j) ≤ 3*e := by
    apply le_trans (G.law.prob_or_le S F)
    exact (add_le_add (miss_single a hx) (irregular_probability a hf)).trans_eq (by ring)
  have hv : G.law.prob V ≤ (Kernel.wide A Y D R).card * (d/n) := hit_wide a hf D R
  have hle : G.law.prob (fun j => (S j ∨ F j) ∨ (V j ∨ N j)) ≤
      3*e + (Kernel.wide A Y D R).card * (d/n) + G.law.prob N := by
    rw [add_assoc]
    exact (G.law.prob_or_le _ _).trans (add_le_add hs
      ((G.law.prob_or_le V N).trans (add_le_add hv le_rfl)))
  apply le_trans _ hle
  apply G.law.prob_mono
  rintro j ⟨_,U,ht',hy',_,hf'⟩
  have htu : T = U := by
    by_contra hn
    exact disjoint_left.mp (t.disjoint i ht ht' hn) hy hy'
  subst U
  by_cases hf : S j ∨ F j
  · exact Or.inl hf
  exact Or.inr (tube a t hu i ht hy hx j hf'
    (Classical.byContradiction fun h => hf (.inr h))
    (fun y h => Classical.byContradiction fun h' => hf (.inl ⟨y,h,h'⟩)) R)

theorem active_bound (he : 0 ≤ e) (hd : 0 ≤ d) (hu : A.act Y u ⊆ Y)
    (hx : x ∈ Y) (R : ℕ) :
    p.mean (fun i => G.law.prob (fun j => Active A Y B₀ ρ u (G.word j) (C i) x)) ≤
      3*e + (Kernel.wide A Y D R).card * (d/n) + R*e := by
  apply le_trans (p.mean_mono (fun i => at_terminal a t he hd hu i x R))
  rw [p.mean_add,p.mean_const]
  apply add_le_add le_rfl
  unfold FiniteLaw.prob
  rw [p.mean_comm G.law (fun i j => flag (narrow A Y D R (G.word j ++ u) (C i) x))]
  exact G.law.mean_le fun j => short_pairs t he hx _
    (list_card A Y D R (G.word j ++ u) x)
    (fun y => A.evalFrom y (G.word j ++ u))

end Cerny.Triple.Incidence
