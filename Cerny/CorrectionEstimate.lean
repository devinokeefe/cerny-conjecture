module

public import Cerny.CorrectionAssemble

/-!
# Case B, §§8.3–8.4. Quantitative bound on every common suffix rank

These bounds use a common visible set for every mask. The suffix law and its
kernel are chosen independently of each short word. There is no union bound
over short words.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ α Λ : Type*} [Fintype σ] [DecidableEq σ] [Fintype Λ]
    {A : DFA α σ} {X Y Z Z₀ R : Finset σ}
    {valid : (σ → ℝ) → Prop} {err : (σ → ℝ) → σ → ℝ}
    {K : σ → σ → ℝ} {η H : ℝ}

/-- The simultaneous measurement estimate of Part 7. -/
structure VisibleReadout (Y : Finset σ) (valid : (σ → ℝ) → Prop)
    (err : (σ → ℝ) → σ → ℝ) (K : σ → σ → ℝ) (η H : ℝ) : Prop where
  read : ∀ S, valid S → ∀ x ∈ Y, |err S x - measurement K x S| ≤ η
  bound : ∀ S, valid S → ∀ x, |measurement K x S| ≤ H

omit [DecidableEq σ] in
theorem VisibleReadout.mono {Y' : Finset σ} (h : VisibleReadout Y valid err K η H)
    (hY : Y' ⊆ Y) : VisibleReadout Y' valid err K η H :=
  ⟨fun S hs x hx => h.read S hs x (hY hx), h.bound⟩

variable {q : FiniteLaw Λ} {B : Λ → List α} {a : ℝ}

/-- B8.3.24. The common law reads the restricted error, with the extra
cost proportional to the number of missing labels. -/
theorem VisibleReadout.shift (h : VisibleReadout Y valid err K η H)
    (hη : 0 ≤ η) (hH : 0 ≤ H)
    (hB : ∀ j, A.fullImage (B j) ⊆ X)
    (hatom : AtomBound q (fun j x => A.evalFrom x (B j)) a)
    (x : σ) (u : List α) (b : σ → ℝ)
    (hv : ∀ j, valid (A.pushRow (u ++ B j) b)) :
    |(q.mean fun j => restrictRow Y (err (A.pushRow (u ++ B j) b))
        (A.evalFrom x (u ++ B j))) -
      (q.mean fun j => measurement K (A.evalFrom x (u ++ B j)) (A.pushRow (u ++ B j) b))| ≤
      η + H * ((X \ Y).card * a) := by
  apply mean_readout_on q (Y := Y) (z := fun j => A.evalFrom x (u ++ B j)) hη hH
  · refine (q.prob_mono ?_).trans (hatom.hit (A.evalFrom x u) (X \ Y))
    intro j hj
    rw [DFA.evalFrom_of_append] at hj
    exact Finset.mem_sdiff.mpr ⟨hB j (A.mem_fullImage.mpr ⟨_, rfl⟩), hj⟩
  · intro j hj
    rw [restrictRow, ite_eq_left hj]
    exact h.read _ (hv j) _ hj
  · intro j hj
    rw [restrictRow, ite_eq_right hj, zero_sub, abs_neg]
    exact h.bound _ (hv j) _

/-- Total expected score error, including both the unshifted and the
shifted measurement and the correction for failed second draws. -/
def scoreError (m κ ρ ε β : ℝ) (s : ℕ) : ℝ :=
  m * (m * (2 * (κ / s + 2 * ρ))) + 2 * (m * ((ε + ρ) + (ε + β)))

theorem scoreError_mono {m M κ ρ ε ε' β : ℝ} {s : ℕ}
    (hm : 0 ≤ m) (hmM : m ≤ M) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hε : 0 ≤ ε) (hε' : ε ≤ ε') (hβ : 0 ≤ β) :
    scoreError m κ ρ ε β s ≤ scoreError M κ ρ ε' β s := by
  have ht : (0 : ℝ) ≤ 2 := by norm_num
  have hc := mul_nonneg ht (add_nonneg (div_nonneg hκ (Nat.cast_nonneg s)) (mul_nonneg ht hρ))
  have hs := add_nonneg (add_nonneg hε hρ) (add_nonneg hε hβ)
  have hM := hm.trans hmM
  exact add_le_add (mul_le_mul hmM (mul_le_mul_of_nonneg_right hmM hc) (mul_nonneg hm hc) hM)
    (mul_le_mul_of_nonneg_left (mul_le_mul hmM
      (add_le_add (add_le_add hε' le_rfl) (add_le_add hε' le_rfl)) hs hM) ht)

variable {M s L : ℕ} {V : Submodule ℝ (σ → ℝ)} {κ ρ τ r : ℝ}
    {b e : σ → ℝ}

/-- B8.4.11. An integral code with a visible readout and one sufficiently
stable averaged kernel gives a finite bound on any lower bound r for the
ranks of the terminal words. -/
theorem FixedCorrection.rank_bound
    (h : FixedCorrection A Y Z₀ valid err q B M τ b e)
    (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (hcode : IntegralCode X valid M err V)
    (hvis : VisibleReadout Y valid err K η H)
    (hb : UnitRowOn b Z) (hm : (M : ℝ) < ∑ x, b x)
    (hz : Z₀ ⊆ Z)
    (hB : ∀ j, A.fullImage (B j) ⊆ X)
    (hatom : AtomBound q (fun j x => A.evalFrom x (B j)) a)
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hH : 0 ≤ H) (hτ : 0 ≤ τ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hr : ∀ i, r ≤ (A.rank (B i) : ℝ))
    (hs : 0 < s) (hL : Fintype.card σ ≤ L)
    (hfan : ∀ x ∈ Z₀, ∀ y ∈ Z₀, x ≠ y → A.FanAt x y R s L)
    (hK : ∀ x y, 0 ≤ K x y) (hdiag : ∀ x, 1 ≤ 2 * K x x)
    (hrow : ∀ z, ∑ y ∈ R, meanKernel A q B K z y ≤ κ)
    (hshift : ∀ x ∈ Z₀, ∀ u : List α, u.length ≤ L →
      (∑ y ∈ Z, |meanKernel A q B K x y -
        meanKernel A q B K (A.evalFrom x u) (A.evalFrom y u)|) ≤ ρ) :
    r ≤ ((finrank ℝ V + (X \ Y).card : ℕ) : ℝ) + (Fintype.card σ : ℝ) *
      scoreError M κ ρ (η + H * ((X \ Y).card * a)) (2 * M * τ) s := by
  have hmem (x : σ) (hx : e x ≠ 0) : x ∈ Z₀ := h.support (mem_rowSupport.mpr hx)
  have hc := hcode.restrict Y
  let f := fun u j => restrictRow Y (err (A.pushRow (u ++ B j) b))
  have hmain := rank_le_of_readout A hconn hsync hb e h.integral
    (h.mass.trans_lt hm) (fun x hx => hz (hmem x hx)) _ q B hκ hρ hr hs hL R
    (fun x y hx hy => hfan x (hmem x hx) y (hmem y hy)) K hK hdiag hrow
    (fun x hx => hshift x (hmem x hx)) f
    (fun u hu j => hc.code _ (h.images u hu j).1)
    (fun u hu j => hc.integral _ (h.images u hu j).1)
    (fun u hu j => (h.images u hu j).2)
    (fun x _ u hu => hvis.shift hη hH hB hatom x u b (fun j => (h.images u hu j).1))
    h.base
  have hε := add_nonneg hη (mul_nonneg hH (mul_nonneg (Nat.cast_nonneg (X \ Y).card) ha))
  have hβ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg M)) hτ
  exact hmain.trans (add_le_add (Nat.cast_le.mpr (restricted_space_bound V X Y))
    (mul_le_mul_of_nonneg_left (scoreError_mono (massAbs_nonneg _) h.mass
      hκ hρ hε le_rfl hβ) (Nat.cast_nonneg _)))

end Cerny
