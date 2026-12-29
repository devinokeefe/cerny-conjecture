module

public import Cerny.CorrectionEstimate

/-!
# Case B, §8.4. Combined extension estimate

The only set fixed in advance for the code is the visible subset Y₀ of X.
The bound permits a further loss of Δ positions while preparing the first
return. All the hypotheses concern the initial chart, the given laws, or
the single stable image from §8.2.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ α Ω Λ : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω] [Fintype Λ]
    {A : DFA α σ} {X Y Y₀ Z₀ R : Finset σ}
    {M D T L s F Δ : ℕ} {V : Submodule ℝ (σ → ℝ)}
    {err : (σ → ℝ) → σ → ℝ} {K : σ → σ → ℝ}
    {a δ τ κ ρ η H r : ℝ}

omit [Fintype σ] in
theorem trimmed_count_le (hX : Y₀ ⊆ X) (hY : Y ⊆ Y₀)
    (hδ : 0 < δ) (hΔ : (Y₀.card - (Y.card : ℝ)) * δ ≤ Δ * δ) :
    (X \ Y).card ≤ (X \ Y₀).card + Δ := by
  have h := le_of_mul_le_mul_right hΔ hδ
  have hi : Y₀.card ≤ Δ + Y.card := by exact_mod_cast sub_le_iff_le_add.mp h
  rw [Finset.card_sdiff_of_subset (hY.trans hX), Finset.card_sdiff_of_subset hX]
  omega

/-- B8.4.12. End-to-end finite extension estimate from the visible integral
code, the short fans, and the averaged kernel comparison. -/
theorem rank_bound_of_visible_code
    (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (hcode : IntegralCode X (History A (setRow R) X T) M err V)
    (hvis : VisibleReadout Y₀ (History A (setRow R) X T) err K η H)
    (hy : Y₀ ⊆ X) (hm : M < R.card)
    (p : FiniteLaw Ω) (C : Ω → List α)
    (q : FiniteLaw Λ) (B : Λ → List α) (v : List α)
    (hinit : ∃ S, History A (setRow R) X L S)
    (hbudget : (M^2 + 2) * L ≤ T) (hprot : A.Protected R (T + v.length))
    (hC : ∀ i, (C i).length ≤ L ∧ A.act X (C i) ⊆ X)
    (hB : ∀ j, A.fullImage (B j) ⊆ X)
    (hlen : ∀ i j, (C i).length + v.length + Fintype.card σ + (B j).length ≤ L)
    (hlC : ∀ i, X.card - (A.act X (C i)).card ≤ D)
    (hl : ∀ j, X.card - (A.act X (v ++ B j)).card ≤ D)
    (hv : X.card - (A.act X v).card ≤ D)
    (hpC : AtomBound p (fun i x => A.evalFrom x (C i)) a)
    (hqB : AtomBound q (fun j x => A.evalFrom x (B j)) a)
    (ha : 0 ≤ a) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (hη : 0 ≤ η) (hH : 0 ≤ H) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (htrim : (transportCost D (finrank ℝ V) M : ℝ) ≤ Δ * δ)
    (hgap : SelectionGap M
      (((X \ Y₀).card + Δ) + (2 * D + (A.act X v \ Z₀).card))
      (transportCost D (finrank ℝ V) M + ((X \ Y₀).card + Δ)) a δ τ)
    (hr : ∀ i, r ≤ (A.rank (B i) : ℝ))
    (hs : 0 < s) (hF : Fintype.card σ ≤ F)
    (hz : Z₀ ⊆ A.act X v)
    (hfan : ∀ x ∈ Z₀, ∀ y ∈ Z₀, x ≠ y → A.FanAt x y R s F)
    (hK : ∀ x y, 0 ≤ K x y) (hdiag : ∀ x, 1 ≤ 2 * K x x)
    (hrow : ∀ z, ∑ y ∈ R, meanKernel A q B K z y ≤ κ)
    (hshift : ∀ x ∈ Z₀, ∀ u : List α, u.length ≤ F →
      (∑ y ∈ A.act X v, |meanKernel A q B K x y -
        meanKernel A q B K (A.evalFrom x u) (A.evalFrom y u)|) ≤ ρ) :
    r ≤ ((finrank ℝ V + ((X \ Y₀).card + Δ) : ℕ) : ℝ) + (Fintype.card σ : ℝ) *
      scoreError M κ ρ (η + H * ((((X \ Y₀).card + Δ : ℕ) : ℝ) * a)) (2 * M * τ) s := by
  obtain ⟨Y, I, hY, hcount, hp⟩ := hcode.prepare Y₀ p C δ (fun i => (hC i).2) hlC
  have hsize := trimmed_count_le hy hY hδ (hcount.trans htrim)
  have hsel := hgap.mono ha hδ.le hτ le_rfl (Nat.add_le_add_right hsize _)
    (Nat.add_le_add_left hsize _)
  obtain ⟨b, e, hb, hbsum, he⟩ := history_fixed_pair hcode hp hpC ha hδ.le hτ q B v
    hinit hbudget hprot hC hB hlen hl hv hsel
  have hmass : (M : ℝ) < ∑ x, b x := by rw [hbsum]; exact_mod_cast hm
  have hmain := he.rank_bound hconn hsync hcode (hvis.mono hY) hb hmass hz hB hqB
    ha hη hH hτ hκ hρ hr hs hF hfan hK hdiag hrow hshift
  have hε := add_nonneg hη (mul_nonneg hH (mul_nonneg (Nat.cast_nonneg (X \ Y).card) ha))
  have hβ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg M)) hτ
  have hcost := add_le_add (le_refl η)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) ha) hH)
  exact hmain.trans (add_le_add (Nat.cast_le.mpr (Nat.add_le_add_left hsize _))
    (mul_le_mul_of_nonneg_left (scoreError_mono (Nat.cast_nonneg M) le_rfl
      hκ hρ hε hcost hβ) (Nat.cast_nonneg _)))

end Cerny
