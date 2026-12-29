module

public import Cerny.RatioTwoRows

/-!
# Physical ratio two. The matrix of a random partial matching

All rows and columns are summed on the first chart. The two coordinates
of each retained pair occur with the same probability. There is no
conditioning on the endpoint being covered.
-/

@[expose] public section
noncomputable section

namespace Cerny.RatioTwo

open Finset Pulse Diffuse

variable {ι Ω : Type*} {n : ℕ} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    [Fintype Ω] {d : FiniteLaw Ω} {W : Ω → List ι} {C : Ω → Finset (Fin n)}

def weight (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (d : FiniteLaw Ω)
    (W : Ω → List ι) (C : Ω → Finset (Fin n)) (x y : Fin n) : ℝ :=
  d.prob (fun i => adjacent A Y (W i) (C i) x y)

theorem edge_present {x y : Fin n} (h : 0 < weight A Y d W C x y) :
    ∃ i, adjacent A Y (W i) (C i) x y := by
  by_contra hn
  exact h.not_ge (d.mean_le fun i => (flag_of_false
    (show ¬ adjacent A Y (W i) (C i) x y from fun he => hn ⟨i,he⟩)).le)

theorem weight_symm (x y : Fin n) :
    weight A Y d W C x y = weight A Y d W C y x := by
  unfold weight
  congr 1
  funext i
  apply propext
  constructor
  · rintro ⟨hx,hy,hne,he,hm⟩
    exact ⟨hy,hx,Ne.symm hne,he.symm,he ▸ hm⟩
  · rintro ⟨hy,hx,hne,he,hm⟩
    exact ⟨hx,hy,Ne.symm hne,he.symm,he ▸ hm⟩

theorem weight_sum (d : FiniteLaw Ω)
    (h : ∀ i, ∀ z ∈ C i, (cell A Y (W i) z).card = 2) (x : Fin n) :
    ∑ y ∈ Y, weight A Y d W C x y = d.prob (fun i => x ∈ A.hits Y (W i) (C i)) := by
  unfold weight FiniteLaw.prob
  rw [← d.mean_sum Y (fun y i => flag (adjacent A Y (W i) (C i) x y))]
  congr 1
  funext i
  have he : (∑ y ∈ Y, flag (adjacent A Y (W i) (C i) x y)) =
      ∑ y, flag (adjacent A Y (W i) (C i) x y) := by
    apply sum_subset (subset_univ _)
    intro y _ hn
    exact flag_of_false fun e => hn e.2.1
  rw [he, Diffuse.row_sum (h i)]
  norm_num

theorem weight_total (d : FiniteLaw Ω)
    (h : ∀ i, ∀ z ∈ C i, (cell A Y (W i) z).card = 2) :
    (∑ x ∈ Y, ∑ y ∈ Y, weight A Y d W C x y) =
      2 * d.mean (fun i => ((C i).card : ℝ)) := by
  simp_rw [weight_sum d h, FiniteLaw.prob]
  rw [← d.mean_sum Y (fun x i => flag (x ∈ A.hits Y (W i) (C i))),
    ← d.mul_mean 2 (fun i => ((C i).card : ℝ))]
  congr 1
  funext i
  have hs : A.hits Y (W i) (C i) ⊆ Y := filter_subset _ _
  rw [Sparse.flag_sum, filter_mem_eq_inter, inter_eq_right.mpr hs, Diffuse.count_cells (h i)]
  norm_cast

end Cerny.RatioTwo
