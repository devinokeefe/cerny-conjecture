module

public import Cerny.RecordsSink
public import Cerny.Targets

/-!
# Part 1.1. Equivalence with an actual short reset word

Both directions preserve the cutoff for each ε. The state-space
version permits a finite type of any prescribed universe. Reindexing
changes neither the alphabet nor the word.
-/

@[expose] public section

namespace Cerny

universe u v

theorem uniformSubcubic_iff_reset_word :
    UniformSubcubic.{u} ↔
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ (α : Type u) [Fintype α] (A : DFA α (Fin n)), A.Synchronizing →
          ∃ w : List α, A.IsReset w ∧ (w.length : ℝ) ≤ ε * (n : ℝ) ^ 3 := by
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn⟩ := h ε hε
    refine ⟨n₀, ?_⟩
    intro n hsize α _ A hs
    obtain ⟨w, hw, hl⟩ := A.exists_shortest_reset hs
    exact ⟨w, hw, by rw [hl]; exact hn n hsize α A hs⟩
  intro h ε hε
  obtain ⟨n₀, hn⟩ := h ε hε
  refine ⟨n₀, ?_⟩
  intro n hsize α _ A hs
  obtain ⟨w, hw, hl⟩ := hn n hsize α A hs
  exact (Nat.cast_le.mpr (A.resetThreshold_le hw)).trans hl

theorem uniformSubcubic_iff_reset_word_finite :
    UniformSubcubic.{u} ↔
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (σ : Type v) [Fintype σ], n₀ ≤ Fintype.card σ →
        ∀ (α : Type u) [Fintype α] (A : DFA α σ), A.Synchronizing →
          ∃ w : List α, A.IsReset w ∧
            (w.length : ℝ) ≤ ε * (Fintype.card σ : ℝ) ^ 3 := by
  rw [uniformSubcubic_iff_reset_word]
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn⟩ := h ε hε
    refine ⟨n₀, ?_⟩
    intro σ _ hsize α _ A hs
    let e := Fintype.equivFin σ
    obtain ⟨w, hw, hl⟩ := hn _ hsize α (DFA.reindex e A) (hs.reindex e)
    exact ⟨w, (A.reindex_isReset_iff e w).mp hw, hl⟩
  intro h ε hε
  obtain ⟨n₀, hn⟩ := h ε hε
  refine ⟨n₀, ?_⟩
  intro n hsize α _ A hs
  let e : Fin n ≃ ULift.{v} (Fin n) := Equiv.ulift.symm
  have he : Fintype.card (ULift.{v} (Fin n)) = n :=
    (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  obtain ⟨w, hw, hl⟩ := hn _ (hsize.trans_eq he.symm) α (DFA.reindex e A) (hs.reindex e)
  rw [he] at hl
  exact ⟨w, (A.reindex_isReset_iff e w).mp hw, hl⟩

end Cerny
