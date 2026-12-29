module

public import Cerny.CorrectionRows

/-!
# Case B, §8.4. Counting surviving directions

The common vector and common target space are fixed in B8.4.10. A word may
fail on its own exceptional draws. No intersection over short words occurs.
-/

@[expose] public section

noncomputable section

open Module

namespace Cerny

universe u v r

variable {V : Type v} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- B8.4.8. Each image outside a fixed subspace can add at most one dimension. -/
theorem range_le_finrank_add_exceptions (f : V →ₗ[ℝ] V)
    (L : Submodule ℝ V) (s t : Finset V)
    (hspan : Submodule.span ℝ (s : Set V) = ⊤)
    (hmem : ∀ v ∈ s, f v ∈ L ∨ v ∈ t) :
    finrank ℝ f.range ≤ finrank ℝ L + t.card := by
  classical
  let T := Submodule.span ℝ ((t.image f : Finset V) : Set V)
  have hle : f.range ≤ L ⊔ T := by
    rw [← Submodule.map_top, ← hspan, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    rcases hmem v hv with h | h
    · exact (show L ≤ L ⊔ T from le_sup_left) h
    · exact (show T ≤ L ⊔ T from le_sup_right)
        (Submodule.subset_span (Finset.mem_image_of_mem f h))
  have hdim : finrank ℝ T ≤ t.card :=
    (finrank_span_finset_le_card (R := ℝ) (t.image f)).trans Finset.card_image_le
  exact (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_add_le_finrank_add_finrank L T).trans (Nat.add_le_add_left hdim _))

/-- B8.4.9. Real charges of size at least one cover the exceptional directions. -/
theorem range_le_finrank_add_sum (f : V →ₗ[ℝ] V) (L : Submodule ℝ V)
    (s : Finset V) (hspan : Submodule.span ℝ (s : Set V) = ⊤)
    (a : V → ℝ) (ha : ∀ v ∈ s, 0 ≤ a v)
    (hgood : ∀ v ∈ s, a v < 1 → f v ∈ L) :
    (finrank ℝ f.range : ℝ) ≤ (finrank ℝ L : ℝ) + ∑ v ∈ s, a v := by
  classical
  let t := s.filter fun v => 1 ≤ a v
  have hbad : ∀ v ∈ s, f v ∈ L ∨ v ∈ t := by
    intro v hv
    rcases lt_or_ge (a v) 1 with h | h
    · exact Or.inl (hgood v hv h)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hv, h⟩)
  have hc : (t.card : ℝ) ≤ ∑ v ∈ s, a v := by
    unfold t
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro v hv
    split
    · assumption
    · exact ha v hv
  have h := range_le_finrank_add_exceptions f L s t hspan hbad
  have h' : (finrank ℝ f.range : ℝ) ≤ (finrank ℝ L : ℝ) + (t.card : ℝ) := by
    exact_mod_cast h
  exact h'.trans (add_le_add le_rfl hc)

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ]
    {Ω : Type r} [Fintype Ω]

/-- B8.4.10. The error allowance is per short word. The suffix law and initial row
must be independent of the chosen short word. -/
theorem rank_le_of_common_row (A : DFA α σ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (b : σ → ℝ) (hb : (∑ x, b x) ≠ 0) (L : Submodule ℝ (σ → ℝ))
    (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (B : Ω → List α) (r ε : ℝ) (hr : ∀ i, r ≤ (A.rank (B i) : ℝ))
    (charge : List α → Ω → ℝ)
    (hpos : ∀ u : List α, u.length < Fintype.card σ → ∀ i, 0 ≤ charge u i)
    (hsmall : ∀ u : List α, u.length < Fintype.card σ →
      (∑ i, p i * charge u i) ≤ ε)
    (hgood : ∀ u : List α, u.length < Fintype.card σ → ∀ i,
      charge u i < 1 → A.pushRow (u ++ B i) b ∈ L) :
    r ≤ (finrank ℝ L : ℝ) + (Fintype.card σ : ℝ) * ε := by
  classical
  obtain ⟨s, hcard, hspan, hw⟩ := A.shortSpan_generators hc hs hb
  let w : (σ → ℝ) → List α := fun v =>
    if hv : v ∈ s then Classical.choose (hw v hv) else []
  have hw' (v : σ → ℝ) (hv : v ∈ s) :
      (w v).length < Fintype.card σ ∧ A.pushRow (w v) b = v := by
    simp only [w, dite_eq_left hv]
    exact Classical.choose_spec (hw v hv)
  have hi (i : Ω) :
      r - (finrank ℝ L : ℝ) ≤ ∑ v ∈ s, charge (w v) i := by
    have hd := range_le_finrank_add_sum (A.pushRow (B i)) L s hspan
      (fun v => charge (w v) i) (fun v hv => hpos _ (hw' v hv).1 i) (by
        intro v hv h
        have h' := hgood _ (hw' v hv).1 i h
        rwa [DFA.pushRow_append, (hw' v hv).2] at h')
    have hl : (A.rank (B i) : ℝ) ≤ (finrank ℝ (A.pushRow (B i)).range : ℝ) := by
      exact_mod_cast A.rank_le_finrank_pushRow (B i)
    exact sub_le_iff_le_add'.mpr ((hr i).trans (hl.trans hd))
  apply sub_le_iff_le_add'.mp
  calc
    _ = ∑ i, p i * (r - (finrank ℝ L : ℝ)) := by
      rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ ∑ i, p i * ∑ v ∈ s, charge (w v) i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hp i)
    _ = ∑ v ∈ s, ∑ i, p i * charge (w v) i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _v ∈ s, ε := Finset.sum_le_sum fun v hv => hsmall _ (hw' v hv).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

end Cerny

