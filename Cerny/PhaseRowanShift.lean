module

public import Cerny.PhaseRowanSlope

/-!
# Rowan. Comparing on either side of a short inserted word
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan.ClipGame.Saddle

open scoped Classical

universe u v

variable {ι : Type u} [Finite ι] {Λ : Type v} [Fintype Λ] {n a b a' b' : ℕ}
    {G : ClipGame ι Λ n} {δ : ℝ}
    (z : G.Saddle δ a b) (w : G.Saddle δ a' b')

def test (h : List ι) (i : Λ) (x : Fin n) : ℝ :=
  z.first.mean fun p => G.cost (p.val ++ h) i x

def entry (h : List ι) (D : Λ → Finset (Fin n)) (i : Λ) (x : Fin n) : ℝ :=
  if x ∈ D i then δ else z.test h i x

theorem test_nonneg (h : List ι) (i : Λ) (x : Fin n) : 0 ≤ z.test h i x :=
  z.first.mean_nonneg fun _ => G.nonneg _ _ _

theorem entry_nonneg (hδ : 0 ≤ δ) (h : List ι) (D : Λ → Finset (Fin n))
    (i : Λ) (x : Fin n) : 0 ≤ z.entry h D i x :=
  ite_nonneg hδ (z.test_nonneg h i x)

theorem entry_eq (h : List ι) (D : Λ → Finset (Fin n)) :
    G.law.mean (fun i => ∑ x ∈ G.T, z.entry h D i x) =
      z.first.mean (fun p => G.score δ (p.val ++ h) D) := by
  unfold score
  rw [z.first.mean_comm]
  apply congrArg G.law.mean
  funext i
  rw [z.first.mean_sum G.T (fun x p =>
    if x ∈ D i then δ else G.cost (p.val ++ h) i x)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ D i <;> simp only [entry, test, hx, ↓reduceIte, FiniteLaw.mean_const]

/-- The maximizing strategy in the earlier game guards the clipped cost
against each individual longer suffix. -/
theorem clipped_lower (h : List ι) (hh : h.length ≤ b) :
    z.value ≤ G.law.mean (fun i => ∑ x ∈ G.T, min δ (z.test h i x)) := by
  let D := fun i => G.T.filter fun x => δ ≤ z.test h i x
  apply le_trans (z.lower (⟨h, hh⟩, D))
  rw [← show G.law.mean (fun i => ∑ x ∈ G.T, z.entry h D i x) =
      z.first.mean (fun p => G.payoff δ p (⟨h, hh⟩, D)) from z.entry_eq h D]
  apply G.law.mean_mono
  intro i
  apply Finset.sum_le_sum
  intro x hx
  simp only [entry, D, Finset.mem_filter, hx, true_and, min_def, le_refl]

/-- The later minimizing strategy guards the score against each
individual extension of the earlier prefix. -/
theorem shifted_upper (g : List ι) (hg : a + g.length ≤ a') :
    w.last.mean (fun u => G.law.mean
      (fun i => ∑ x ∈ G.T, z.entry (g ++ u.1.val) u.2 i x)) ≤ w.value := by
  simp_rw [z.entry_eq]
  rw [w.last.mean_comm]
  apply z.first.mean_le
  intro p
  have hl : (p.val ++ g).length ≤ a' := by
    rw [List.length_append]
    exact (Nat.add_le_add p.property le_rfl).trans hg
  simpa only [payoff, List.append_assoc] using w.upper ⟨_, hl⟩

def spent (g : List ι) (u : Suffix ι Λ n b') (i : Λ) (x : Fin n) :=
  z.entry (g ++ u.1.val) u.2 i x - min δ (z.test (g ++ u.1.val) i x)

theorem spent_nonneg (g : List ι) (u : Suffix ι Λ n b') (i : Λ) (x : Fin n) :
    0 ≤ z.spent g u i x := by
  unfold spent entry
  apply sub_nonneg.mpr
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- R1.3. Uniformly for each shift, the mean gain from recomputing the
discard set is at most the difference of the two values. -/
theorem spent_le (g : List ι) (hg : a + g.length ≤ a') (hk : g.length + b' ≤ b) :
    w.last.mean (fun u => G.law.mean (fun i => ∑ x ∈ G.T, z.spent g u i x))
      ≤ w.value - z.value := by
  simp only [spent, Finset.sum_sub_distrib, FiniteLaw.mean_sub]
  apply sub_le_sub (z.shifted_upper w g hg)
  apply w.last.le_mean
  intro u
  apply z.clipped_lower
  rw [List.length_append]
  exact (Nat.add_le_add le_rfl u.1.property).trans hk

end Cerny.Rowan.ClipGame.Saddle
