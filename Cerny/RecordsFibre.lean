module

public import Cerny.RecordsPrice
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Part 1.3. A small compulsory fibre

Select the fibre once, before the comparison word is varied. Every
comparison of cost strictly less than one preserves a hit in this fibre.
-/

@[expose] public section

namespace DFA.PriceMinimizer

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ]
  {A : DFA α σ} {p : ℝ} {w : List α} (h : A.PriceMinimizer p w)

include h

theorem exists_small_compulsory {K : ℕ} (hK : Fintype.card σ ≤ A.rank w * K) :
    ∃ C : Finset σ, C.Nonempty ∧ C.card ≤ K ∧
      ∀ v : List α, p * v.length < 1 → (C ∩ A.fullImage v).Nonempty := by
  obtain ⟨y, hy, hcard⟩ := Finset.exists_card_fiber_le_of_card_le_mul
    (s := Finset.univ) (f := fun x => A.evalFrom x w) (n := K)
    (A.fullImage_nonempty w) (by rw [Finset.card_univ]; exact hK)
  refine ⟨_, ?_, hcard, ?_⟩
  · obtain ⟨x, hx⟩ := A.mem_fullImage.mp hy
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  intro v hv
  obtain ⟨x, hx, he⟩ := h.meets_fibre hv hy
  exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, hx⟩⟩

theorem exists_compulsory_of_density {δ : ℝ} (hδ : 0 < δ)
    (hd : δ * Fintype.card σ ≤ (A.rank w : ℝ)) :
    ∃ C : Finset σ, C.Nonempty ∧ C.card ≤ ⌈1 / δ⌉₊ ∧
      ∀ v : List α, p * v.length < 1 → (C ∩ A.fullImage v).Nonempty := by
  apply h.exists_small_compulsory
  have h1 : (Fintype.card σ : ℝ) ≤ (A.rank w : ℝ) * (1 / δ) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hδ, mul_comm]
    exact hd
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / δ)) (Nat.cast_nonneg _))
  exact_mod_cast h2

end DFA.PriceMinimizer
