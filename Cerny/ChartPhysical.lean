module

public import Cerny.ChartCap
public import Cerny.ChartStart

/-!
# Case B, Part 6.3. Physical chart data

The cap applies to every word through 5L. The rank and action errors
are real numbers. The uniform return assertion uses the same mixer
followed by the fixed chart word.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    (A : DFA α σ) (R : Finset σ) (d : FiniteLaw Ω) (W : Ω → List α)

structure Physical (δ τ : ℝ) (T H : ℕ) (s E : ℝ) where
  a : List α
  k : ℕ
  L : ℕ
  B : ℕ
  lower : 1 ≤ k
  upper : (k : ℝ) * δ ≤ 2
  gap : (k : ℝ) * (1 + 2 * τ) ≤ (1 - τ) * (k + 1)
  cover : 2 * T ≤ B
  len : a.length ≤ B
  margin : (B : ℝ) * s ≤ L
  short : B ≤ L
  room : B + 9 * L ≤ H
  ratio : |(k : ℝ) * R.card - A.rank a| ≤ E
  stable : ∀ v : List α, v.length ≤ 5 * L →
    (A.rank a : ℝ) - (A.act (A.fullImage a) v).card ≤ E
  cap : ∀ v : List α, v.length ≤ 5 * L → ∀ y, counts A (A.fullImage a) v y ≤ k
  floor : TranslateFloor A (meanCounts A R d W) (A.fullImage a) k τ B

namespace Physical

variable {A R d W} {δ τ s E ε : ℝ} {T H : ℕ}
    (p : Physical A R d W δ τ T H s E)

abbrev X := A.fullImage p.a

theorem return_prob (hr : R.Nonempty) (hp : A.Protected R H)
    (hW : ∀ i, (W i).length ≤ 2 * T) (hm : Mixer A d W ε) (x y : σ) :
    d.prob (fun i => A.evalFrom x (W i ++ p.a) = y) ≤ ε + 1 / R.card := by
  let U := fun i => W i ++ p.a
  let q := FiniteLaw.uniformOn R hr
  have hrow : meanCounts A R d U y ≤ 1 := by
    unfold U
    rw [← push_meanCounts]
    apply push_meanCounts_le hp
    intro i
    have := p.cover
    have := p.len
    have := p.room
    have := p.short
    specialize hW i
    omega
  have hmass : (A.wordLaw d U q).wt y ≤ 1 / R.card := by
    rw [meanCounts_eq A hr] at hrow
    exact (le_div_iff₀' (Nat.cast_pos.mpr (Finset.card_pos.mpr hr))).mpr hrow
  have hc := ((outputLaw A d U x).abs_wt_sub_le_lone (A.wordLaw d U q) y).trans
    ((hm.suffix p.a).input x q)
  have he : d.prob (fun i => A.evalFrom x (W i ++ p.a) = y) = (outputLaw A d U x).wt y := by
    rw [outputLaw, FiniteLaw.wt_transport]
    rfl
  rw [he]
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hc)).trans (add_le_add le_rfl hmass)

end Physical

end Cerny.Chart
