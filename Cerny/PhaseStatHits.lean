module

public import Cerny.PhaseStatRow

/-!
# S2. One common draw comparing two random source sets
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat

open Finset

variable {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    {Ω : Type*} [Fintype Ω] {A : DFA ι σ} {R : Finset σ}

def hits (A : DFA ι σ) (d : FiniteLaw Ω) (X : Ω → Finset σ)
    (G : Draw ι) (v : List ι) (D : Finset σ) : ℝ :=
  d.mean (fun i => G.mean (fun g => (A.hits (X i) (g ++ v) D).card))

theorem hit_mass (A : DFA ι σ) {a : FiniteLaw σ} {d : FiniteLaw Ω}
    {X : Ω → Finset σ} (G : Draw ι) (v : List ι) (D : Finset σ)
    (ha : ∀ f : σ → ℝ, mass d X * a.mean f = d.mean (fun i => ∑ y ∈ X i, f y)) :
    mass d X * (A.wordLaw G.law G.word a).mean (fun y => flag (A.evalFrom y v ∈ D))
      = hits A d X G v D := by
  rw [DFA.mean_wordLaw, ← G.law.mul_mean]
  simp only [ha, ← DFA.evalFrom_of_append, DFA.sum_flag_hits]
  exact G.law.mean_comm d _

/-- S2.2. The comparison word law is chosen from the two unconditional
counting rows before the downstream suffix and test set are observed. -/
theorem Game.compare_sets {M : Game A R} {L₀ : ℕ} (hc : M.Comparison L₀)
    (d : FiniteLaw Ω) (Z E : Ω → Finset σ) :
    ∃ G : Draw ι, M.legal L₀ G ∧ ∀ (v : List ι) (D : Finset σ),
      mass d Z * hits A d E G v D ≤ 2 * mass d E * hits A d Z G v D := by
  obtain ⟨a, ha⟩ := origin_row d Z A.start
  obtain ⟨b, hb⟩ := origin_row d E A.start
  obtain ⟨G, hg, hdom⟩ := hc a b
  refine ⟨G, hg, fun v D => ?_⟩
  let f (y : σ) := flag (A.evalFrom y v ∈ D)
  have ht : (1 / 2 : ℝ) * (A.wordLaw G.law G.word b).mean f ≤
      (A.wordLaw G.law G.word a).mean f := by
    rw [FiniteLaw.mean, FiniteLaw.mean, mul_sum]
    apply sum_le_sum
    intro y _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdom y) (flag_nonneg _)
  rw [← hit_mass A G v D hb, ← hit_mass A G v D ha]
  unfold f at ht
  linarith only [mul_le_mul_of_nonneg_left ht
    (mul_nonneg (mass_nonneg d Z) (mass_nonneg d E))]

end Cerny.Stat
