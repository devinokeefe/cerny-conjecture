module

public import Cerny.ChartPath

/-!
# Case B, Part 6.3. Pushing the deterministic floor

The lower bound from the fixed trajectories holds after every suffix.
The list of terms is fixed once for all suffixes. The inequalities use
the sum of its terms rather than dividing by its length.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] (A : DFA α σ)

structure TranslateFloor (m : σ → ℝ) (X : Finset σ) (k : ℕ) (τ : ℝ) (L : ℕ) where
  ts : List (List α)
  pos : 0 < ts.length
  short : ∀ t ∈ ts, t.length ≤ L
  lower : ∀ v : List α, ∀ y : σ, ts.length * (1 - τ) * counts A X v y ≤
    k * A.pushRow v (translateSum A m ts) y

theorem push_scaled {r s : σ → ℝ} {a b : ℝ} (h : ∀ x, a * r x ≤ b * s x)
    (v : List α) (y : σ) : a * A.pushRow v r y ≤ b * A.pushRow v s y := by
  simp only [DFA.pushRow_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by split <;> simp [h]

private theorem bad_estimate {K b ℓ : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hk : 4 ≤ K * τ) (hb : K * b ≤ 2 * ℓ) :
    (ℓ : ℝ) * (1 - τ) ≤ (ℓ - (b : ℝ)) * (1 - τ / 2) := by
  have h : (K : ℝ) * b ≤ 2 * ℓ := by exact_mod_cast hb
  have hb0 : 0 ≤ (b : ℝ) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left h hτ, mul_le_mul_of_nonneg_right hk hb0,
    mul_nonneg hb0 hτ]

variable [Fintype Ω] {A}

theorem exists_translateFloor {m : σ → ℝ} (hm : ∀ x, 0 ≤ m x)
    (d : FiniteLaw Ω) {W : Ω → List α} {a : List α} {τ : ℝ} {k K ℓ L : ℕ}
    (hτ : 0 ≤ τ) (hk : 4 ≤ K * τ)
    (ha : a.length ≤ L) (hW : ∀ i, (W i ++ a).length ≤ L)
    (hn : Fintype.card σ ≤ 2 ^ ℓ) (hℓ : 0 < ℓ)
    (hb : ∀ x, (2 : ℝ) ^ K * d.prob (fun i =>
      k * A.pushRow a m (A.evalFrom x (W i ++ a)) < 1 - τ / 2) ≤ 1) :
    ∃ w : List α, w.length ≤ ℓ * L ∧ A.fullImage w ⊆ A.fullImage a ∧
    Nonempty (TranslateFloor A m (A.fullImage w) k τ (ℓ * L)) := by
  let P := fun i => W i ++ a
  let B := fun y => k * A.pushRow a m y < 1 - τ / 2
  let f := fun i y => A.evalFrom y (P i)
  obtain ⟨is, hl, h⟩ := trajectory_choice d f B hb hn
  let ts := pathTerms a P is
  have hlen : ts.length = ℓ := (length_pathTerms a P is).trans hl
  let w := pathWord P is
  refine ⟨w, (length_pathWord hW is).trans_eq (by rw [hl]), ?_,
    ⟨⟨ts, hlen.symm ▸ hℓ, ?_, ?_⟩⟩⟩
  · have hsub (js : List Ω) (hj : 0 < js.length) :
        A.fullImage (pathWord P js) ⊆ A.fullImage a := by
      induction js with
      | nil => simp at hj
      | cons i js ih =>
        rw [pathWord]
        by_cases he : js = []
        · simp only [he, pathWord, List.append_nil]
          exact A.fullImage_append_subset _ _
        · exact (A.fullImage_append_subset _ _).trans (ih (List.length_pos_of_ne_nil he))
    exact hsub is (hl.symm ▸ hℓ)
  · intro t ht
    exact (length_of_mem_pathTerms ha hW is t ht).trans_eq (by rw [hl])
  · intro v y
    refine push_scaled A ?_ v y
    intro z
    by_cases hz : z ∈ A.fullImage w
    · obtain ⟨x, rfl⟩ := A.mem_fullImage.mp hz
      rw [setRow, ite_eq_left hz, mul_one, hlen, ← hl]
      exact (bad_estimate hτ hk (hl.symm ▸ h x)).trans
        (trajectory_lower A (Nat.cast_nonneg k) hm a P is x)
    rw [setRow, ite_eq_right hz, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (translateSum_nonneg A hm ts z)

end Cerny.Chart
