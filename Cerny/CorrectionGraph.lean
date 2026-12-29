module

public import Cerny.CorrectionEndpoint
public import Cerny.CorrectionTrim

/-!
# S2(12). Sparse graph at the end of a list

All endpoint error and clipping charges are paid before choosing the
initial graph. The multiplier in the degree estimate may depend on
the desired discarded fraction through the parameter θ.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse.Band

open Finset

theorem aggregate_bound {q n l δ θ ξ d c : ℝ}
    (hq : 0 ≤ q) (hn : 0 ≤ n) (hl : 0 ≤ l) (hδ : 0 ≤ δ)
    (hθ : 0 ≤ θ) (hξ : 0 ≤ ξ) (hd : 0 ≤ d)
    (hc : c ≤ n * (8 * (q+1)^2 * θ + l * (8 * (q+1) * δ)) + 6 * (q+1) * ξ) :
    9 * (c + q * (2 * d) + q * ξ) ≤
      128 * (q+1)^2 * (θ * n + ξ + n*l*δ + d) := by
  have hu : q + 1 ≤ (q+1)^2 := by nlinarith
  have hu' : q ≤ (q+1)^2 := by linarith
  have hd' := mul_le_mul_of_nonneg_right hu' hd
  have hl' := mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_nonneg hn hl) hδ)
  have hx' := mul_le_mul_of_nonneg_right hu hξ
  have hx'' := mul_le_mul_of_nonneg_right hu' hξ
  have hm (x : ℝ) (h : 0 ≤ x) : 0 ≤ (q + 1)^2 * x := by positivity
  linarith only [hc, hd', hl', hx', hx'', hm d hd, hm ξ hξ,
    hm _ (mul_nonneg hθ hn), hm _ (mul_nonneg (mul_nonneg hn hl) hδ)]

variable {σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]

theorem endpoint_graph (U : Finset σ) (t : FiniteLaw Ω) (T : Ω → Finset σ)
    (X : σ → ℝ) (Y : Ω → σ → ℝ) {j : ℕ} {θ δ d d₀ l : ℝ}
    (hj : 1 ≤ j) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hδ : 0 ≤ δ) (hd : 0 < d) (hd₀ : 0 ≤ d₀) (hl : 0 ≤ l)
    (hx : ∀ x, 0 ≤ X x) (hy : ∀ i x, 0 ≤ Y i x)
    (h : ∀ i, ∑ x, Y i x = ∑ x, X x)
    (hx₀ : (∑ x, |X x - flag (x ∈ U)|) ≤ 2 * d₀)
    (z : Account (capacity d θ) (l * allowance j δ)
      (fun x => F j θ (min (X x) j))
      (fun x => t.mean fun i => F j θ (min (Y i x) j))
      (fun x y => pair j θ (min (X x) j) (min (X y) j))
      (fun x y => t.mean fun i => pair j θ (min (Y i x) j) (min (Y i y) j))) :
    ∃ V ⊆ U, ((U \ V).card : ℝ) ≤ 128 * (j+1 : ℝ)^2 *
        (θ * Fintype.card σ + (∑ x, err t Y T j x) + Fintype.card σ * l * δ + d₀) ∧
      ∀ x ∈ V, ((graph V t T (1/(2*(j:ℝ)^2)) x).card : ℝ) ≤ 64 * d / θ^3 := by
  let b := l * allowance j δ
  let a := credit t X Y j θ b
  let e := fun x => a x + j * |X x - flag (x ∈ U)| + j * err t Y T j x
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hp : 0 < capacity d θ := by unfold capacity; positivity
  have ha (x : σ) : 0 ≤ a x := z.one x
  have herr (x : σ) : 0 ≤ err t Y T j x := t.mean_nonneg fun _ => abs_nonneg _
  have he (x : σ) : a x ≤ e x := by
    apply le_trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg j) (abs_nonneg _)))
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (herr x))
  obtain ⟨W, hW, hcost, hm⟩ := z.two
  have hg : (∑ x, ∑ y, W x y) ≤ capacity d θ * (∑ x, e x) :=
    hm.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => he x) hp.le)
  have hjoint (x : σ) (h1 : x ∈ U) (y : σ) (h2 : y ∈ U) :
      1 ≤ (j : ℝ)^2 * joint t T x y + e x + e y + W x y := by
    have hxy := hcost x y
    simp only [pair, t.mean_add] at hxy
    simp only [e, a, b, credit, flag_of_true h1, flag_of_true h2]
    linarith only [hxy, product_left (x := X x) hj' (hx y), product_mean t Y T j hy x y]
  obtain ⟨V, hv, hv', hdeg⟩ := trim_graph U t T e W (zero_lt_one.trans_le hj')
    hp (fun x => (ha x).trans (he x)) hW hg hjoint
  refine ⟨V, hv, hv'.trans ?_, fun x hx => (hdeg x hx).trans_eq ?_⟩
  · have hb : (∑ x, e x) ≤ (∑ x, a x) + (j : ℝ) * (2*d₀) +
        j * (∑ x, err t Y T j x) := by
      simp only [e, sum_add_distrib, ← mul_sum]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx₀
        (Nat.cast_nonneg _))) le_rfl
    apply (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 9)).trans
    exact aggregate_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl hδ hθ.le
      (sum_nonneg fun x _ => herr x) hd₀ (credit_sum t X Y T hθ hθ' hx hy h)
  · unfold capacity
    field_simp
    ring

end Cerny.Sparse.Band
