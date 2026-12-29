module

public import Cerny.CorrectionStable
public import Cerny.CorrectionAssemble

/-!
# Case B, §8.2. A single comparison image

The same output set is used for every insertion of an admissible word.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ α Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA α σ} {X : Finset σ}

/-- Multiplicities of a possibly noninjective image. -/
def counts (A : DFA α σ) (X : Finset σ) (w : List α) : σ → ℝ := A.pushRow w (setRow X)

theorem counts_nonneg (A : DFA α σ) (X : Finset σ) (w : List α) (y : σ) :
    0 ≤ counts A X w y := by
  rw [counts, DFA.pushRow_apply]
  apply Finset.sum_nonneg
  intro x _
  split
  · exact (setRow_unit X).nonneg x
  · exact le_rfl

theorem one_le_counts {w : List α} {y : σ} (h : y ∈ A.act X w) :
    1 ≤ counts A X w y := by
  obtain ⟨x, hx, rfl⟩ := A.mem_act.mp h
  rw [counts, DFA.pushRow_apply]
  apply le_trans _ (Finset.single_le_sum _ (Finset.mem_univ x))
  · simp [setRow, hx]
  · intro z _
    split
    · exact (setRow_unit X).nonneg z
    · exact le_rfl

theorem counts_pairing (A : DFA α σ) (X : Finset σ) (w : List α) (f : σ → ℝ) :
    (∑ y, counts A X w y * f y) = ∑ x ∈ X, f (A.evalFrom x w) := by
  rw [counts, DFA.pushRow_pairing, sum_setRow_mul]

/-- B8.2.10. The chart and its retained subset are selected simultaneously,
before considering any of the insertions. -/
theorem exists_stable_image (p : FiniteLaw Ω) (h : Ω → List α)
    {β ξ ρ ε κ k : ℝ} {F : ℕ} {K : σ → σ → ℝ}
    (hβ : 0 < β) (hξ : 0 ≤ ξ) (hκ : 0 ≤ κ)
    (hcap : ∀ i x, counts A X (h i) x ≤ k)
    (hK : ∀ x y, 0 ≤ K x y) (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ i x, (∑ y, counts A X (h i) y * K x y) ≤ κ)
    (hlo : ∀ i, ∑ x, counts A X (h i) x *
      |κ - ∑ y, counts A X (h i) y * K x y| ≤ (Fintype.card σ : ℝ) * ρ)
    (hhi : ∀ i (u : List α), u.length ≤ F → ∀ x,
      ∑ y, counts A X (h i) y * K (A.evalFrom x u) (A.evalFrom y u) ≤ κ)
    (htest : ∀ x (u : List α), u.length ≤ F →
      ∑ y, pairMass p (fun i => counts A X (h i)) x y *
        |K x y - K (A.evalFrom x u) (A.evalFrom y u)| ≤ ε) :
    ∃ (i : Ω) (Z₀ : Finset σ), Z₀ ⊆ A.act X (h i) ∧
      (A.act X (h i) \ Z₀).card * ξ ≤ (Fintype.card σ : ℝ) * (2 * β * κ + ρ) ∧
      ∀ x ∈ Z₀, ∀ u : List α, u.length ≤ F →
        ∑ y ∈ A.act X (h i), |K x y - K (A.evalFrom x u) (A.evalFrom y u)| ≤
          2 * (ξ + (k / β^2) * ε) + ξ := by
  have hc (i : Ω) := counts_nonneg A X (h i)
  obtain ⟨i, hi⟩ := exists_rare_chart p hc hK hsym hrow hβ.le hκ
  have hz (y : σ) (hy : y ∈ A.act X (h i)) := one_le_counts hy
  obtain ⟨Z₀, hZ, hsize, hs⟩ := stable_subchart (H := 0) (ε := ε) hc hz
    (hcap i) hK hβ hξ hi (hlo i)
  refine ⟨i, Z₀, hZ, hsize, ?_⟩
  intro x hx u hu
  have hstable := hs x hx (fun a b => K (A.evalFrom a u) (A.evalFrom b u))
    (fun _ => hK _ _) (by rw [add_zero]; exact hhi i u hu x) (htest x u hu)
  simpa only [zero_add] using hstable

end Cerny
