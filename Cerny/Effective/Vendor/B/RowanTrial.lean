module

public import Cerny.RowanTrial

/-!
# Rowan (8). Iteration with fixed thresholds

Only the number of levels depends on the polynomial exponent. For each
fixed number of levels the tolerated motion loss is a positive constant.

Modified copy: only `level` is copied. Its witnesses are named by the
definitions below, so the statement is universal instead of existential.
The structure `Trial`, `motionLoss` and `improve` are used from the original.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Rowan

open Cerny Cerny.Rowan

open Stat

universe u

namespace Trial

variable {n N : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {B c v₀ r v : ℝ}

/-- The tolerated motion loss `s` of one level at threshold `v`. -/
def levelS (c v : ℝ) : ℝ := c*v / 2

/-- The error allowance `e` of one level. -/
def levelE (c v : ℝ) : ℝ := min 1 (levelS c v/4)

/-- The gain allowance `a` of one level. -/
def levelA (B c v : ℝ) : ℝ := levelS c v / (4 * (B^2+B+1))

/-- The next threshold of one level. -/
def levelT (B c v : ℝ) : ℝ := min v (levelE c v / (2*B))

/-- The required growth factor of one level. -/
def levelR (B c v : ℝ) : ℝ :=
  max (1/levelT B c v) (max (2/levelE c v) (100 / (levelA B c v*levelS c v/4)))

/-- The next threshold and all three error allowances depend on the old
threshold and the two fixed physical constants. -/
theorem level (hB : 0 < B) (hc : 0 < c) (hv : 0 < v) :
    0 < levelT B c v ∧ levelT B c v ≤ v ∧ 0 < levelS c v ∧
      ∀ {n N : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {v₀ r : ℝ} (q : Trial A B c v₀ r N),
        v ≤ v₀ → q.motionLoss ≤ levelS c v → levelR B c v ≤ r →
        r * time A q.p q.G B v N < time A q.p q.G B (levelT B c v) N := by
  let s := c*v / 2
  let e := min 1 (s/4)
  let a := s / (4 * (B^2+B+1))
  let t := min v (e / (2*B))
  have hs : 0 < s := by unfold s; positivity
  have he : 0 < e := by unfold e; positivity
  have ha : 0 < a := by unfold a; positivity
  have ht : 0 < t := by unfold t; positivity
  refine ⟨ht, min_le_left _ _, hs, ?_⟩
  intro n N ι A v₀ r q hv₀ hl hr
  change max (1/t) (max (2/e) (100 / (a*s/4))) ≤ r at hr
  rw [max_le_iff, max_le_iff] at hr
  apply q.improve hB hv₀ ht (min_le_left _ _) hr.1 ha.le hs.le
    (show e ≤ 1 from min_le_left _ _) (by linarith only [show e ≤ s/4 from min_le_right _ _])
  · unfold a
    field_simp
    exact le_rfl
  · convert hl using 1
    change c * v - c * v / 2 = c * v / 2
    ring
  · have ht' := (le_div_iff₀ (by positivity : 0 < 2*B)).mp
      (show t ≤ e / (2*B) from min_le_right _ _)
    have hr' : 1/r ≤ e/2 := (div_le_iff₀ q.bounds.pos).mpr
      (by linarith only [(div_le_iff₀ he).mp hr.2.1])
    linarith only [hr', ht']
  · exact (div_le_iff₀ (by positivity)).mp hr.2.2

end Trial
end Cerny.Effective.Rowan
