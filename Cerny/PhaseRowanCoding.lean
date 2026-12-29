module

public import Cerny.PhaseRowanDecode
public import Cerny.RowanPrior

/-!
# Rowan (7). A low-entropy record for every unmarked prior
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan.Readout

open Stat Finset Real

universe u

variable {n C C₀ B k K : ℕ} {ι : Type u} [Finite ι] {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {p : Fin n → ℝ} {G F : Draw ι}
    {w : List ι} {α b p₀ ρ R u c D ρ₀ W : ℝ}
    (z : Readout A Y V p G w T C B k K α b p₀ ρ R)

include z

/-- R6.2. The common selector is fixed before sampling from the prior.
The error set depends on that selector and works for every sample. -/
theorem coded_prior (f : Floor A Y U F p C₀ c D ρ₀) (hb : 4 * n ≤ B)
    (hu : 0 ≤ u) (hu' : 100 * (k : ℝ) * u ≤ 1)
    (a : List ι) (ha : A.fullImage a ⊆ Y)
    (hW : ∀ t : List ι, t.length ≤ B → (↑(Y.card - (A.act Y (t ++ a)).card) : ℝ) ≤ W)
    {Ω : Type} [Fintype Ω] (d : FiniteLaw Ω) (v : Ω → List ι) (ℓ : Ω → ℕ)
    (hv : ∀ i, (v i).length ≤ C * ℓ i) (hv' : ∀ i, A.act Y (v i) ⊆ Y)
    (hm : ∀ i x, x ∈ Y → ¬ Mark (2 * k) u (A.pushRow (v i) p) x) :
    let E := (R + 2) * (1 + p₀ * (C * (1 + d.mean (fun j => (ℓ j : ℝ))) + B) + ρ)
    ∃ H ⊆ Y, (H.card : ℝ) ≤ 2 * W + V.card ∧
      Recorded d (fun i => A.pushRow (v i) p) Y H (2 * k) u
        (16 * (capacity n B E α + 1) * log (4 * (n : ℝ))) := by
  classical
  intro E
  choose Z hZ using fun i => exists_rounded (f.row_nonneg (v i)) (f.stays (hv' i)) (hm i)
  have hu₁ : u ≤ 1 := by
    have hk : 1 ≤ (k : ℝ) := by exact_mod_cast z.count
    linarith only [hu', hu, mul_le_mul_of_nonneg_right hk hu]
  have hcap (i : Ω) := f.answers (hZ i) hu₁ (hv' i)
  obtain ⟨a', hsize, q, hq⟩ := z.common hb d v ℓ Z hZ hv hu hu'
  have hn : 0 < n := by simpa using A.card_pos
  have hp := z.slope
  have ht := z.error
  have hR : 0 < R + 2 := by linarith only [z.constant]
  have hα := z.positive
  have hℓ : 0 ≤ d.mean (fun j => (ℓ j : ℝ)) := d.mean_nonneg fun _ => Nat.cast_nonneg _
  have he : 0 < E := by unfold E; positivity
  have hc : 0 ≤ capacity n B E α := by unfold capacity; positivity
  obtain ⟨s, hs, I, hi, g, hI, hbound, herr, hg⟩ :=
    z.selector (δ := capacity n B E α / n) (by positivity) hq
  have htotal (i : Ω) (t : I) : g i t ≤ 2 * n := (hbound i t).trans (hcap i).2
  have hbudget : (∑ t, d.prob (fun i => g i t ≠ k)) ≤ 2 * capacity n B E α := by
    apply herr.trans_eq
    rw [mul_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  obtain ⟨r, hr, hfun⟩ := encode_answers d hn k g hI htotal hc hbudget
  have hmap : A.act Y (s ++ a) ⊆ Y :=
    (A.act_subset_fullImage _ _).trans ((A.fullImage_append_subset s a).trans ha)
  obtain ⟨H, hH, hcard, hd⟩ := decode_origins hmap (fun i => (hcap i).1) r
    (V := V) (fun i j hij => hg i j (hfun i j hij) a ha)
  refine ⟨H, hH, ?_, record_of_code hu hZ r hr hd⟩
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_left (hW s (hs.trans hsize)) (by norm_num)) le_rfl

/-- R6.3. Rowan (7), in a form affine in the mean number of draws.
The constants are independent of the prior, its support, and its index type. -/
theorem coding (f : Floor A Y U F p C₀ c D ρ₀) (hb : 4 * n ≤ B)
    (hu : 0 ≤ u) (hu' : 100 * (k : ℝ) * u ≤ 1)
    (a : List ι) (ha : A.fullImage a ⊆ Y)
    (hW : ∀ t : List ι, t.length ≤ B → (↑(Y.card - (A.act Y (t ++ a)).card) : ℝ) ≤ W) :
    Coding A p Y C (2 * k) u (2 * W + V.card)
      (16 * (64 * (R + 2) * (1 + p₀ * ((C : ℝ) + B) + ρ) *
        (1 + (n : ℝ)^2 / B) / α + 1) * log (4 * (n : ℝ)))
      (16 * 64 * (R + 2) * p₀ * C * (1 + (n : ℝ)^2 / B) / α * log (4 * (n : ℝ))) := by
  intro Ω hΩ d v ℓ hv hv' hm
  obtain ⟨H, hH, hc, hrec⟩ := z.coded_prior f hb hu hu' a ha hW d v ℓ hv hv' hm
  refine ⟨H, hH, hc, ?_⟩
  convert hrec using 1
  unfold capacity
  ring

end Cerny.Rowan.Readout
