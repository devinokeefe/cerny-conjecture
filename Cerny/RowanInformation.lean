module

public import Cerny.RowanGain
public import Cerny.RowanStopDrift

/-!
# Rowan (8). Information along a stopped trajectory

The earlier stopping rule selects the times that can be charged. At a
selected time both the child and current conditional estimates refer to
the later stopping rule. Thus their accumulated errors are bounded by one
common remaining horizon.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

variable {Ω : Type} [Fintype Ω] {X σ T : Type*} [Fintype σ] [Fintype T]

def residual (step : Ω → X → X) (late : X → Prop) (P : X → σ → ℝ) (B : ℝ)
    (N : ℕ) (x : X) (z : Path Ω N) (y : σ) :=
  over B (P (stop step late N x z).2 y)

variable (p : FiniteLaw Ω) (step : Ω → X → X) (late : X → Prop) (P : X → σ → ℝ)
    {δ B e a s u : ℝ}

/-- One node with a witness. The entropy is conditional only through the
root state x, so this lemma applies verbatim at every branch. -/
theorem active_gain {N : ℕ} {x : X} (hx : late x)
    (A : Path Ω (N+1) → T) {f : T → ℝ} (hf : ∀ t, 0 ≤ f t ∧ f t ≤ B)
    (y : σ) (hy : P x y ≤ B)
    (hs : s ≤ p.mean (fun i => |P (step i x) y - P x y|))
    (hδ : 0 ≤ δ) (hd : ∀ z, |p.mean (fun i => P (step i z) y) - P z y| ≤ δ)
    (ha : 0 ≤ a) (he : e ≤ 1) (he' : 4 * e ≤ s)
    (hsmall : 4 * a * (B^2 + B + 1) ≤ s)
    (herr : B * u + ((N+1:ℕ):ℝ) * δ ≤ e)
    (hest : ∀ z, |f (A z) - min (P (stop step late (N+1) x z).2 y) B| ≤ B*u) :
    p.mean (fun i => budget (iid p N) (fun z => A (i,z))
      (residual step late P B N (step i x))) + a*s/4 ≤
      budget (iid p (N+1)) A (residual step late P B (N+1) x) := by
  let R := fun z : Ω × Path Ω N => residual step late P B (N+1) x z
  have hR (i : Ω) : (fun z => R (i,z)) = residual step late P B N (step i x) := by
    funext z y'
    simp only [R, residual, stop_on step late hx]
  have hnow := (stop_estimate p step late (fun w => P w y) hδ hd hest).trans herr
  have herr' : B * u + (N : ℝ) * δ ≤ e := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at herr
    linarith only [herr, hδ]
  have hafter (i : Ω) : |(iid p N).mean (fun z => f (A (i,z))) +
      (iid p N).mean (fun z => R (i,z) y) - P (step i x) y| ≤ e := by
    simp only [R, residual, stop_on step late hx]
    apply le_trans _ herr'
    apply stop_estimate p step late (fun w => P w y) hδ hd
    intro w
    simpa only [stop_on step late hx] using hest (i,w)
  have hw := witness_gain p (iid p N) A (R := R)
    (fun _ _ => over_nonneg _ _) ha hf y hy hs he he' hsmall hnow hafter
  simp only [hR] at hw
  exact hw

theorem passive_gain {N : ℕ} {x : X} (hx : late x) (A : Path Ω (N+1) → T) (B : ℝ) :
    p.mean (fun i => budget (iid p N) (fun z => A (i,z))
      (residual step late P B N (step i x))) ≤
      budget (iid p (N+1)) A (residual step late P B (N+1) x) := by
  let R := fun z : Ω × Path Ω N => residual step late P B (N+1) x z
  have hR (i : Ω) : (fun z => R (i,z)) = residual step late P B N (step i x) := by
    funext z y'
    simp only [R, residual, stop_on step late hx]
  have hw := budget_mono p (iid p N) A (R := R) (fun _ _ => over_nonneg _ _)
  simp only [hR] at hw
  exact hw

theorem information (early selected : X → Prop) (K : σ → Prop)
    (hsub : ∀ x, early x → late x)
    (hsel : ∀ x, early x → selected x → ∃ y, K y ∧ P x y ≤ B ∧
        s ≤ p.mean (fun i => |P (step i x) y - P x y|))
    (hδ : 0 ≤ δ) (hd : ∀ y z, |p.mean (fun i => P (step i z) y) - P z y| ≤ δ)
    (ha : 0 ≤ a) (he : e ≤ 1) (he' : 4 * e ≤ s)
    (hsmall : 4 * a * (B^2 + B + 1) ≤ s)
    {N : ℕ} (herr : B * u + (N : ℝ) * δ ≤ e)
    (x : X) (A : Path Ω N → T) (f : T → σ → ℝ)
    (hf : ∀ t y, 0 ≤ f t y ∧ f t y ≤ B)
    (hest : ∀ z y, K y → |f (A z) y - min (P (stop step late N x z).2 y) B| ≤ B*u) :
    a*s/4 * visits p step early (fun w => flag (selected w)) N x ≤
      budget (iid p N) A (residual step late P B N x) := by
  induction N generalizing x with
  | zero =>
    rw [visits, mul_zero]
    exact budget_nonneg _ _ (fun _ _ => over_nonneg _ _)
  | succ N ih =>
    by_cases hx : early x
    · have hlate := hsub x hx
      have herr' : B * u + (N : ℝ) * δ ≤ e := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at herr
        linarith only [herr, hδ]
      have hchild (i : Ω) := ih herr' (step i x) (fun z => A (i,z)) (by
        intro w y hy
        simpa only [stop_on step late hlate] using hest (i,w) y hy)
      have hmean := p.mean_mono hchild
      rw [p.mul_mean] at hmean
      rw [visits, ite_eq_left hx, mul_add, add_comm]
      by_cases hy : selected x
      · rw [flag_of_true hy, mul_one]
        obtain ⟨y, hy, hb, hm⟩ := hsel x hx hy
        exact (add_le_add hmean le_rfl).trans (active_gain p step late P hlate A
          (f := fun t => f t y) (fun t => hf t y) y hb hm hδ (hd y) ha he he'
          hsmall herr (fun z => hest z y hy))
      · rw [flag_of_false hy, mul_zero, add_zero]
        exact hmean.trans (passive_gain p step late P hlate A B)
    · rw [visits, ite_eq_right hx, mul_zero]
      exact budget_nonneg _ _ (fun _ _ => over_nonneg _ _)

end Cerny.Rowan
