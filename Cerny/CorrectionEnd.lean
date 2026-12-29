module

public import Cerny.CorrectionReadout
public import Cerny.Fan

/-!
# Case B, §§8.2–8.4. Quantitative final estimate from a common readout

Each input is finite. All multiplicative losses are displayed in the
conclusion of B8.3.15, including the cost of rare misreadings.
-/

@[expose] public section

noncomputable section

namespace Cerny

open Module

universe u v r
variable {α : Type u} {σ : Type v} {Ω : Type r} [Fintype σ] [DecidableEq σ] [Fintype Ω]

omit [Fintype σ] [DecidableEq σ] in
/-- B8.3.14. A mean readout estimate from a common visible set. -/
theorem mean_readout_on (p : FiniteLaw Ω) {Y : Finset σ} {z : Ω → σ}
    {f g : Ω → ℝ} {η D τ : ℝ} (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hmiss : p.prob (fun i => z i ∉ Y) ≤ τ)
    (hread : ∀ i, z i ∈ Y → |f i - g i| ≤ η)
    (hbound : ∀ i, z i ∉ Y → |f i - g i| ≤ D) :
    |p.mean f - p.mean g| ≤ η + D * τ :=
  (p.abs_mean_sub_le_of_good (P := fun i => z i ∉ Y) hη
    (fun i hi => hread i (not_not.mp hi)) hbound).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmiss hD))

/-- B8.3.15. Once the row and preimages are fixed, power errors enter with
coefficients given by the first and second powers of the correction mass. -/
theorem rank_le_of_readout (A : DFA α σ)
    (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    {a : σ → ℝ} {Z : Finset σ} (ha : UnitRowOn a Z)
    (e : σ → ℝ) (he : IntegralRow e) (hmass : massAbs e < ∑ x, a x)
    (heZ : ∀ x, e x ≠ 0 → x ∈ Z)
    (V : Submodule ℝ (σ → ℝ)) (p : FiniteLaw Ω) (B : Ω → List α)
    {r κ ρ ε β : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hr : ∀ i, r ≤ (A.rank (B i) : ℝ))
    {s L : ℕ} (hs : 0 < s) (hL : Fintype.card σ ≤ L) (R : Finset σ)
    (hfan : ∀ x y, e x ≠ 0 → e y ≠ 0 → x ≠ y → A.FanAt x y R s L)
    (K : σ → σ → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hdiag : ∀ x, 1 ≤ 2 * K x x)
    (hrow : ∀ z, ∑ r ∈ R, meanKernel A p B K z r ≤ κ)
    (hshift : ∀ x, e x ≠ 0 → ∀ u : List α, u.length ≤ L →
      (∑ y ∈ Z, |meanKernel A p B K x y -
        meanKernel A p B K (A.evalFrom x u) (A.evalFrom y u)|) ≤ ρ)
    (f : List α → Ω → σ → ℝ)
    (hclose : ∀ u : List α, u.length < Fintype.card σ → ∀ i,
      A.pushRow (u ++ B i) a - f u i ∈ V)
    (hint : ∀ u : List α, u.length < Fintype.card σ → ∀ i, IntegralRow (f u i))
    (hmax : ∀ u : List α, u.length < Fintype.card σ → ∀ i, score (f u i) ≤ score e)
    (hread : ∀ x, e x ≠ 0 → ∀ u : List α, u.length < Fintype.card σ →
      |(p.mean fun i => f u i (A.evalFrom x (u ++ B i))) -
       (p.mean fun i => measurement K (A.evalFrom x (u ++ B i))
        (A.pushRow (u ++ B i) a))| ≤ ε)
    (hbase : ∀ x, e x ≠ 0 → |(p.mean fun i => f [] i (A.evalFrom x (B i))) - e x| ≤ β) :
    r ≤ (finrank ℝ V : ℝ) + (Fintype.card σ : ℝ) *
      (massAbs e * (massAbs e * (2 * (κ / s + 2 * ρ))) +
        2 * (massAbs e * ((ε + ρ) + (ε + β)))) := by
  have hmk : ∀ x y, 0 ≤ meanKernel A p B K x y := fun _ _ =>
    p.mean_nonneg (fun _ => hK _ _)
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hd : 0 ≤ 2 * (κ / s + 2 * ρ) :=
    mul_nonneg htwo (add_nonneg (div_nonneg hκ (Nat.cast_nonneg _)) (mul_nonneg htwo hρ))
  refine rank_le_of_maximal_score A hconn hsync a e he hmass V p.wt p.nonneg p.sum_eq_one
    B r _ _ hd hr f hclose hint hmax ?_ ?_
  · intro u hu x y hx hy hxy
    have h := shifted_kernel_bound_of_fan (hfan x y hx hy hxy) hs (heZ y hy)
      hmk hrow (hshift x hx) u (hu.le.trans hL)
    exact (collision_le_meanKernel A p B K hK hdiag u x y).trans
      (mul_le_mul_of_nonneg_left h htwo)
  · intro u hu x hx
    exact shifted_readout A p B K ha (heZ x hx) u f (e x) ρ ε β
      (hshift x hx u (hu.le.trans hL))
      (fun w hw => hread x hx w (hw.trans_lt hu)) (hbase x hx)

end Cerny

