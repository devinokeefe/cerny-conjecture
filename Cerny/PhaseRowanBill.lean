module

public import Cerny.PhaseRowanShift

/-!
# Rowan. Simultaneous reliability on any short orbit basis
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan.ClipGame.Saddle

open scoped Classical

universe u v

variable {ι : Type u} [Finite ι] {Λ : Type v} [Fintype Λ] {n a b a' b' : ℕ}
    {G : ClipGame ι Λ n} {δ : ℝ}
    (z : G.Saddle δ a b) (w : G.Saddle δ a' b')

def bill (S : Finset (List ι)) (u : Suffix ι Λ n b') (i : Λ) (x : Fin n) :=
  z.entry ([] ++ u.1.val) u.2 i x + ∑ g ∈ S, z.spent g u i x

theorem bill_nonneg (hδ : 0 ≤ δ) (S : Finset (List ι)) (u : Suffix ι Λ n b')
    (i : Λ) (x : Fin n) : 0 ≤ z.bill S u i x :=
  add_nonneg (z.entry_nonneg hδ _ _ _ _)
    (Finset.sum_nonneg fun _ _ => z.spent_nonneg _ _ _ _)

/-- A failed reading is paid once by the baseline if its coordinate
was discarded. Otherwise a shifted excess pays for it. -/
theorem bill_pays (hδ : 0 ≤ δ) (S : Finset (List ι)) (u : Suffix ι Λ n b')
    (i : Λ) (x : Fin n) (g : List ι) (hg : g ∈ S)
    (h : 2 * δ < z.test (g ++ u.1.val) i x) : δ ≤ z.bill S u i x := by
  by_cases hx : x ∈ u.2 i
  · unfold bill
    rw [entry, ite_eq_left hx]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => z.spent_nonneg _ _ _ _)
  have h₁ : δ ≤ z.spent g u i x := by
    rw [spent, entry, ite_eq_right hx]
    linarith only [h, min_le_left δ (z.test (g ++ u.1.val) i x)]
  apply h₁.trans
  exact (Finset.single_le_sum (fun g _ => z.spent_nonneg g u i x) hg).trans
    (le_add_of_nonneg_left (z.entry_nonneg hδ _ _ _ _))

theorem bill_total (S : Finset (List ι)) (ha : a + n ≤ a') (hb : n + b' ≤ b)
    (hS : ∀ g ∈ S, List.length g ≤ n) :
    w.last.mean (fun u => G.law.mean (fun i => ∑ x ∈ G.T, z.bill S u i x)) ≤
      w.value + S.card * (w.value - z.value) := by
  have hsum (u : Suffix ι Λ n b') (i : Λ) :
      (∑ x ∈ G.T, z.bill S u i x) =
        (∑ x ∈ G.T, z.entry ([] ++ u.1.val) u.2 i x) +
        ∑ g ∈ S, ∑ x ∈ G.T, z.spent g u i x := by
    simp only [bill, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := G.T) (t := S)]
  simp only [hsum, FiniteLaw.mean_add]
  apply add_le_add (z.shifted_upper w [] (by simp only [List.length_nil]; omega))
  simp_rw [G.law.mean_sum S (fun g i => ∑ x ∈ G.T, z.spent g _ i x)]
  rw [w.last.mean_sum S (fun g u => G.law.mean (fun i => ∑ x ∈ G.T, z.spent g u i x))]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro g hg
  have := hS g hg
  exact z.spent_le w g (by omega) (by omega)

end Cerny.Rowan.ClipGame.Saddle
