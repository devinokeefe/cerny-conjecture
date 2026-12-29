module

public import Cerny.CorrectionGraph
public import Cerny.RecordsCalibrated
public import Cerny.RecordsDrift
public import Cerny.PhaseStatProgram

/-!
# S2. Initial graph from the deterministic program

The one-coordinate drift bound, the two integer comparison bounds and
the endpoint discrepancy imply sparsity for the actual initial mask.
All errors are finite, including the accumulated mixing error.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse

open Finset Scale Stat Chart Band

universe u

variable {n H b d d₀ : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {B : List ι}
    {Ω : Type} [Fintype Ω] {α δ : ℝ}
    {p : FiniteLaw Ω} {W : Ω → List ι}

theorem program_approximate (f : FullInput A B H b d d₀ α δ p W)
    {S : List (List ι)} (hs : f.program.Allows S) :
    Approximate f.program.G S d d₀ ((A.rank B : ℝ) * (n : ℝ)^(-12:ℝ))
      (fun v => A.pushRow v (referenceRow A B p W))
      (fun v => counts A (A.fullImage B) v) := by
  constructor
  · intro v hv s x
    have hh := (f.program_drift v s (hs v hv).1 (hs v hv).2).1
    exact (le_abs_self _).trans ((single_le_sum
      (fun _ _ => abs_nonneg _) (mem_univ x)).trans hh)
  · intro s x
    exact Chart.push_nonneg A (fun _ => reference_nonneg _) s x
  · intro s x
    refine ⟨(A.hits (A.fullImage B) s {x}).card, ?_⟩
    rw [counts_apply, ← A.sum_flag_hits]
    simp only [mem_singleton]
  · intro s
    exact (f.program_drift [] s (by simp) (by simp [DFA.rank])).2.1
  · intro v hv s i
    exact (f.program_drift v s (hs v hv).1 (hs v hv).2).2.2 i

/-- S2(4) from the stationary-statistical estimates (8)–(12). -/
theorem initial_graph (f : FullInput A B H b d d₀ α δ p W)
    {S : List (List ι)} (hs : f.program.Allows S) {j : ℕ} (hj : 1 ≤ j)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : 0 < d) (he : d₀ ≤ d) :
    let T := run f.program.G S
    let ξ := discrepancy A B (referenceRow A B p W) j T
    let δ' := (A.rank B : ℝ) * (n : ℝ)^(-12:ℝ)
    ∃ U ⊆ A.fullImage B, ((A.fullImage B \ U).card : ℝ) ≤
        128 * (j+1 : ℝ)^2 * (θ * n + ξ + n * (S.length : ℝ) * δ' + d₀) ∧
      ∀ x ∈ U, ((graph U T.law (fun i => A.act (A.fullImage B) (T.word i))
        (1 / (2 * (j : ℝ)^2)) x).card : ℝ) ≤ 64 * d / θ^3 := by
  intro T ξ δ'
  let μ := referenceRow A B p W
  let X := fun (v : List ι) => A.pushRow v μ
  have hδ' : 0 ≤ δ' := by unfold δ'; positivity
  have ha := program_approximate f hs
  have hb := ha.account j hθ hθ' hδ' (Nat.cast_nonneg _) (Nat.cast_le.mpr he)
  have hx : ∑ x, |X [] x - flag (x ∈ A.fullImage B)| ≤ 2 * (d₀ : ℝ) := by
    have hh (x : Fin n) : flag (x ∈ A.fullImage B) = setRow (A.fullImage B) x := by
      by_cases hu : x ∈ A.fullImage B <;> simp [setRow, hu]
    simp only [X, A.pushRow_nil, hh]
    exact f.reference_close
  have hr := endpoint_graph (A.fullImage B) T.law (fun i => A.act (A.fullImage B) (T.word i))
    (X []) (fun i => X (T.word i)) hj hθ hθ' hδ' (Nat.cast_pos.mpr hd)
    (Nat.cast_nonneg d₀) (Nat.cast_nonneg S.length)
    (ha.nonneg []) (fun i => ha.nonneg (T.word i))
    (fun _ => by simp only [X, A.pushRow_sum]) hx hb
  rw [Fintype.card_fin] at hr
  exact hr

end Cerny.Sparse
