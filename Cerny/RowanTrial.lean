module

public import Cerny.RowanScale

/-!
# Rowan (8). Iteration with fixed thresholds

Only the number of levels depends on the polynomial exponent. For each
fixed number of levels the tolerated motion loss is a positive constant.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Stat

universe u

/-- Common data for all levels in the iteration. The motion loss is
kept out of this structure so it can be reduced one level at a time. -/
structure Trial {n : ℕ} {ι : Type u} (A : DFA ι (Fin n))
    (B c v₀ r : ℝ) (N : ℕ) where
  Y : Finset (Fin n)
  U : Finset (Fin n)
  G : Draw ι
  p : Fin n → ℝ
  C : ℕ
  D : ℝ
  ρ : ℝ
  E : ℝ
  L₀ : ℝ
  L₁ : ℝ
  b : ℝ
  price : ℝ
  σ : ℝ
  bounds : Scale n N r
  small : r ≤ (n : ℝ)
  floor : Floor A Y U G p C c D ρ
  start : ∀ v, 0 < v → v ≤ v₀ → r^4 ≤ time A p G B v N
  coding : ∀ v, 0 < v → v ≤ v₀ → Coding A p Y C B v E L₀ L₁
  excess : Excess A p C b price σ
  price_pos : 0 ≤ price
  price_bound : (price * C) * r^3 ≤ 1
  cap : b ≤ B
  additive : 0 ≤ σ ∧ σ ≤ 1
  error : 0 ≤ ρ
  drift : (N : ℝ) * (Y.card * ρ) ≤ 1/r
  rare : (E + D) / Y.card + ρ ≤ 1/8
  exceptions : 0 ≤ E
  intercept : 0 ≤ L₀ ∧ L₀ ≤ r^3
  slope : 0 ≤ L₁ ∧ L₁*r^2 ≤ 1

namespace Trial

variable {n N : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {B c v₀ r v : ℝ}

def motionLoss (q : Trial A B c v₀ r N) := q.D * (B / q.Y.card + q.ρ)

theorem improve (q : Trial A B c v₀ r N) (hB : 0 < B) (hv : v ≤ v₀)
    {u a s e : ℝ} (hu : 0 < u) (huv : u ≤ v) (hr : 1/u ≤ r)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (he : e ≤ 1) (he' : 4*e ≤ s)
    (hgain : 4 * a * (B^2 + B + 1) ≤ s)
    (hmotion : q.motionLoss ≤ c * v - s)
    (herr : B * u + 1 / r ≤ e) (hlarge : 100 ≤ r * (a*s/4)) :
    r * time A q.p q.G B v N < time A q.p q.G B u N := by
  have hn := q.bounds.nonempty
  have hN := Nat.cast_pos.mp q.bounds.cap_pos
  have h₀ : 1 / (n : ℝ) ≤ u := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hn), mul_comm]
    exact (div_le_iff₀ hu).mp (hr.trans q.small)
  have hi := q.floor.time_inequality (q.coding u hu (huv.trans hv)) q.excess hn hN
    q.error hB huv h₀ q.cap q.price_pos q.exceptions q.intercept.1 q.slope.1
    ha hs he he' hgain (le_sub_comm.mp hmotion) ((add_le_add le_rfl q.drift).trans herr)
    q.rare
  rw [← mul_assoc q.price] at hi
  exact q.bounds.growth (q.start v (hu.trans_le huv) hv)
    (time_nonneg _ _ _ _ _ _) (mul_nonneg q.price_pos (Nat.cast_nonneg _))
    q.additive.1 q.additive.2 q.price_bound q.intercept.2 q.slope.2 q.slope.1 hlarge hi

/-- The next threshold and all three error allowances depend on the old
threshold and the two fixed physical constants. -/
theorem level (hB : 0 < B) (hc : 0 < c) (hv : 0 < v) :
    ∃ t τ R : ℝ, 0 < t ∧ t ≤ v ∧ 0 < τ ∧
      ∀ {n N : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {v₀ r : ℝ} (q : Trial A B c v₀ r N),
        v ≤ v₀ → q.motionLoss ≤ τ → R ≤ r →
        r * time A q.p q.G B v N < time A q.p q.G B t N := by
  let s := c*v / 2
  let e := min 1 (s/4)
  let a := s / (4 * (B^2+B+1))
  let t := min v (e / (2*B))
  have hs : 0 < s := by unfold s; positivity
  have he : 0 < e := by unfold e; positivity
  have ha : 0 < a := by unfold a; positivity
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, s, max (1/t) (max (2/e) (100 / (a*s/4))),
    ht, min_le_left _ _, hs, ?_⟩
  intro n N ι A v₀ r q hv₀ hl hr
  rw [max_le_iff, max_le_iff] at hr
  apply q.improve hB hv₀ ht (min_le_left _ _) hr.1 ha.le hs.le
    (show e ≤ 1 from min_le_left _ _) (by linarith only [show e ≤ s/4 from min_le_right _ _])
  · unfold a
    field_simp
    exact le_rfl
  · convert hl using 1
    unfold s
    ring
  · have ht' := (le_div_iff₀ (by positivity : 0 < 2*B)).mp
      (show t ≤ e / (2*B) from min_le_right _ _)
    have hr' : 1/r ≤ e/2 := (div_le_iff₀ q.bounds.pos).mpr
      (by linarith only [(div_le_iff₀ he).mp hr.2.1])
    linarith only [hr', ht']
  · exact (div_le_iff₀ (by positivity)).mp hr.2.2

end Trial
end Cerny.Rowan
