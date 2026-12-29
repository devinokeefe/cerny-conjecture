module

public import Cerny.ChartMarked
public import Cerny.ChartPhysical
public import Cerny.ChartTangent
public import Cerny.CodeSparse

/-!
# Case B, Part 6.4. A probability bound for all retained cells

The one-step draw W is independent of the fixed trajectory list.
Inequality (7) follows by marking any violated retained output, applying
the fixed-prefix estimate to each translate and using the exact floor.
No extra cost is charged for the length of the terminal word.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA α σ} {R Y : Finset σ} {d : FiniteLaw Ω} {W : Ω → List α}
    {τ δ s E D p ε : ℝ} {M T H : ℕ}

theorem Terminal.overfull (t : Terminal A R d W τ p E) (q : Physical A R d W δ τ T H s D)
    (hr : R.Nonempty) (hm : Mixer A d W ε) (hW : ∀ i, (W i).length ≤ 2 * T)
    (hp : 0 ≤ p) (hM : p * M ≤ 1) (ht : τ ≤ 1)
    (hY : ∀ y ∈ Y, A.pushRow t.ℓ (meanCounts A R d W) y ≤ 1 + τ)
    (v : List α) (hv : v.length + q.B + 2 * T ≤ M) :
    τ * d.prob (fun i => ∃ y ∈ Y, q.k < ∑ x ∈ fibre A t.ℓ y, counts A q.X (v ++ W i) x)
      ≤ 3 * (p * M) + R.card * ε := by
  let U := fun i => v ++ W i ++ t.ℓ
  let P := fun i => ∃ y ∈ Y, q.k < ∑ x ∈ fibre A t.ℓ y, counts A q.X (v ++ W i) x
  have hex (i : Ω) : ∃ y, P i → y ∈ Y ∧ q.k < counts A q.X (U i) y := by
    by_cases hi : P i
    · obtain ⟨y, hy, h⟩ := hi
      exact ⟨y, fun _ => ⟨hy, by unfold U; rw [counts_append_fibre]; exact h⟩⟩
    · exact ⟨A.start, fun h => (hi h).elim⟩
  choose z hz using hex
  refine q.floor.probability q.lower ht q.gap (z := z) (U := U) (P := P)
    (fun i hi => (hz i hi).2) ?_
  intro u hu
  have hc (i : Ω) : p * (u ++ v ++ W i).length ≤ p * M := by
    apply mul_le_mul_of_nonneg_left _ hp
    apply Nat.cast_le.mpr
    have := q.floor.short u hu
    specialize hW i
    simp only [List.length_append]
    omega
  have h := t.tangent hr hm (u ++ v) hM hc
  apply le_trans _ h
  apply d.mean_mono
  intro i
  have hy : P i → A.pushRow t.ℓ (meanCounts A R d W) (z i) ≤ 1 + τ :=
    fun hi => hY _ (hz i hi).1
  simpa only [U, List.append_assoc] using
    (marked_le_gap (x := A.pushRow (u ++ v ++ W i ++ t.ℓ) (meanCounts A R d W)) hy)

end Cerny.Chart
