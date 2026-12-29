module

public import Cerny.PhaseRowanPass
public import Cerny.PhaseRowanTested

/-!
# Rowan. The game for an arbitrary prior of integer rows
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat

universe u

variable {n C B k K : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y V T : Finset (Fin n)} {p : Fin n → ℝ} {G : Draw ι} {w : List ι}
    {α b p₀ ρ R u : ℝ} {Ω : Type*} [Fintype Ω]

/-- The prefix and suffix are placed before the independently sampled G.
Terminal coordinates are tested separately for each mixer outcome. -/
def readingGame (A : DFA ι (Fin n)) (G : Draw ι) (w : List ι) (T : Finset (Fin n))
    (d : FiniteLaw Ω) (Z : Ω → Fin n → ℕ) (k : ℕ) : ClipGame ι G.Ω n where
  law := G.law
  T := T
  cost v i x := d.prob fun j => read A (v ++ G.word i ++ w) (Z j) x ≠ k
  nonneg _ _ _ := d.prob_nonneg _

def capacity (n B : ℕ) (E α : ℝ) : ℝ :=
  64 * E * (1 + (n : ℝ)^2 / B) / α

theorem capacity_margin {E α : ℝ} (hn : 0 < n) (hb : 4 * n ≤ B)
    (he : 0 < E) (ha : 0 < α) :
    E + n * (E / (↑(B / n) : ℝ)) < α * n * (capacity n B E α / n) := by
  have hJ : 0 < B / n := Nat.div_pos (by omega) hn
  have hJ' : 0 < (↑(B / n) : ℝ) := by exact_mod_cast hJ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb' : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hbound : (B : ℝ) ≤ 2 * n * (↑(B / n) : ℝ) := by
    have hm := Nat.mod_lt B hn
    have h := Nat.mod_add_div B n
    have h' := Nat.mul_le_mul_left n hJ
    exact_mod_cast (show B ≤ 2 * n * (B / n) by rw [mul_assoc]; omega)
  have hr : n * (E / (↑(B / n) : ℝ)) ≤ 2 * E * ((n : ℝ)^2 / B) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hJ' hb']
    linarith only [mul_le_mul_of_nonneg_left hbound
      (show 0 ≤ (n : ℝ) * E by positivity)]
  have hv : α * n * (capacity n B E α / n) = 64 * E * (1 + (n : ℝ)^2 / B) := by
    unfold capacity
    field_simp
  rw [hv]
  linarith only [hr, he, (show 0 ≤ E * ((n : ℝ)^2 / B) by positivity)]

namespace Readout

variable (z : Readout A Y V p G w T C B k K α b p₀ ρ R)
include z

/-- R4.1. A common prefix law gives reliable bounded terminal readings
for every short orbit menu. -/
theorem common [Finite ι] (hb : 4 * n ≤ B)
    (d : FiniteLaw Ω) (v : Ω → List ι) (ℓ : Ω → ℕ)
    (Z : Ω → Fin n → ℕ) (h : ∀ i, Rounded (A.pushRow (v i) p) k u (Z i))
    (hv : ∀ i, (v i).length ≤ C * ℓ i) (hu : 0 ≤ u)
    (hs : 100 * (k : ℝ) * u ≤ 1) :
    let E := (R + 2) * (1 + p₀ * (C * (1 + d.mean (fun j => (ℓ j : ℝ))) + B) + ρ)
    let M := readingGame A G w T d Z k
    ∃ a : ℕ, a ≤ B ∧ ∃ q : FiniteLaw (Words ι a),
      M.Passes B (capacity n B E α / n) (fun t i => live A T (t ++ G.word i ++ w) K) q := by
  intro E M
  have hn : 0 < n := by simpa using A.card_pos
  have hp := z.slope
  have ht := z.error
  have hR : 0 < R + 2 := by linarith only [z.constant]
  have hα := z.positive
  have hℓ : 0 ≤ d.mean (fun j => (ℓ j : ℝ)) := d.mean_nonneg fun _ => Nat.cast_nonneg _
  have he : 0 < E := by unfold E; positivity
  apply M.exists_pass hn (by omega) (by unfold capacity; positivity) _ he.le
    (capacity_margin hn hb he hα)
  · intro t hlen i
    exact ⟨Finset.filter_subset _ _, z.coverage t hlen i⟩
  intro g hg
  apply (z.wrong_mean d v ℓ Z h hv hu hs g hg).trans
  unfold E
  exact mul_le_mul_of_nonneg_left (by linarith only) hR.le

end Readout

end Cerny.Rowan
