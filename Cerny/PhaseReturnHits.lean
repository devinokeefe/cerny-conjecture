module

public import Cerny.RecordsRatio

/-!
# S1. One prescribed advance on a chart

A single comparison word places most of the nonsingleton origins of
the chosen terminal inside the current set. The comparison is made
with the inputs missing from the current set and needs no mixing.
-/

@[expose] public section

namespace DFA

variable {α σ : Type*} [DecidableEq σ] {A : DFA α σ}
    {Y Z M : Finset σ} {v b g : List α} {L d : ℕ}

/-- S1.1. Restricting the initial set can only reduce absolute loss. -/
theorem loss_subset (A : DFA α σ) (hz : Z ⊆ Y) (v : List α) :
    Z.card - (A.act Z v).card ≤ Y.card - (A.act Y v).card := by
  have hh : A.hits Y [] Z = Z := by
    ext x
    simp only [mem_hits, evalFrom_nil]
    exact ⟨And.right, fun hx => ⟨hz hx, hx⟩⟩
  have hu := A.card_hits_add_card_act_le Y Z [] v
  rw [hh, List.nil_append] at hu
  omega

lemma card_hits_subset (A : DFA α σ) (Y Z M : Finset σ) (v : List α) :
    (A.hits Y v M).card ≤ (A.hits Z v M).card + (A.hits (Y \ Z) v M).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hy, hx'⟩ := A.mem_hits.mp hx
  by_cases hz : x ∈ Z
  · exact Finset.mem_union_left _ (A.mem_hits.mpr ⟨hz, hx'⟩)
  · exact Finset.mem_union_right _ (A.mem_hits.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hz⟩, hx'⟩)

variable [Fintype σ]

/-- S1.2. A single prefix keeps at least four fifths of the indicated
hits in the current set. -/
theorem WordComparison.preserve_hits (hc : A.WordComparison L (1 / 2))
    (hy : Y.Nonempty) (hz : 10 * (Y \ Z).card ≤ Y.card) (M : Finset σ) (b : List α) :
    ∃ v : List α, v.length ≤ L ∧ 4 * (A.hits Y (v ++ b) M).card ≤
      5 * (A.hits Z (v ++ b) M).card := by
  obtain ⟨v, hv, h⟩ := hc.select_fraction Y (Y \ Z) M hy b
  have hm : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hy)
  have hz' : 10 * ((Y \ Z).card : ℝ) ≤ Y.card := by exact_mod_cast hz
  have ha : 5 * ((A.hits (Y \ Z) (v ++ b) M).card : ℝ) ≤ (A.hits Y (v ++ b) M).card := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [h, mul_le_mul_of_nonneg_right hz'
      (Nat.cast_nonneg (α := ℝ) (A.hits Y (v ++ b) M).card)]
  have hb : 5 * (A.hits (Y \ Z) (v ++ b) M).card ≤
      (A.hits Y (v ++ b) M).card := by exact_mod_cast ha
  have hsum := A.card_hits_subset Y Z M (v ++ b)
  exact ⟨v, hv, by omega⟩

/-- S1.3. Transfer at least half the initial loss to each sufficiently
large subset. All counts refer to the same terminal word. -/
theorem WordComparison.transfer_loss (hc : A.WordComparison L (1 / 2))
    (hy : Y.Nonempty) (hz : 10 * (Y \ Z).card ≤ Y.card)
    (hret : ∀ v : List α, v.length ≤ L → A.act Y (v ++ b) ⊆ Y)
    (hsmall : ∀ v : List α, v.length ≤ L →
      10 * (Y.card - (A.act Y (v ++ b)).card) ≤ d)
    (hg : d ≤ Y.card - (A.act Y g).card) :
    ∃ v : List α, v.length ≤ L ∧
      d ≤ 2 * (Z.card - (A.act Z ((v ++ b) ++ g)).card) := by
  obtain ⟨M, hm, he, htwo⟩ := A.exists_collision_subset Y g
  obtain ⟨v, hv, hhit⟩ := hc.preserve_hits hy hz M b
  have hpart := Finset.card_sdiff_add_card_eq_card hm
  have hsafe := hsmall v hv
  have hlow := A.hits_return_lower Y M (v ++ b) hm (hret v hv)
  have hcost := A.card_hits_add_card_act_le Z M (v ++ b) g
  exact ⟨v, hv, by omega⟩

end DFA
