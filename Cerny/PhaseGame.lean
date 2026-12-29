module

public import Cerny.PhaseAffine
public import Cerny.PhaseTransform
public import Cerny.PhaseCosts
public import Cerny.PhaseMinimax

/-!
# B.2. Terminal game on a fixed finite prior

The actions include every terminal word, all auxiliary vectors and all
admissible tangents. The histories are shortest realizations of state
transformations. A shift on the history side can use its full length
during comparison because the history penalty is subtracted.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

structure TerminalGame (ι Ω R Q T : Type*) [Fintype Ω] [Fintype T] where
  A : DFA ι Q
  prior : FiniteLaw Ω
  X : Ω → R → Q
  grid : Grid T
  price : ℕ → ℝ
  B : ℝ

structure Action (ι Q T : Type*) where
  word : List ι
  aux : Auxiliary Q Q T

namespace TerminalGame

open Finset

variable {ι Ω R Q T : Type*} [Fintype Ω] [Fintype T]
    (G : TerminalGame ι Ω R Q T)

def eval (w : List ι) (x : Q) : Q := G.A.evalFrom x w

def outputs (z : Transform G.A) (ω : Ω) (r : R) : Q := z.act (G.X ω r)

def fixedRows (z : Transform G.A) : Rows Ω R Q := Rows.slice G.prior G.outputs z

variable [Fintype Q] [DecidableEq Q] [Fintype R]

def rows (σ : FiniteLaw (Transform G.A)) : Rows (Transform G.A × Ω) R Q :=
  Rows.joint σ G.prior G.outputs

def terminal (v : List ι) : ℝ :=
  4 * G.A.rank v + terminalCost (G.price v.length)

/-- Only shifts used in the later column menu need this bound. The
terminal charge may include a barrier enforcing a local length cutoff. -/
def ShiftAffordable (y : ℕ) (u : ℝ) : Prop :=
  ∀ l, terminalCost (G.price (y + l)) - terminalCost (G.price l) ≤
    24 * u * (1 + (G.price l + G.price l ^ 2))

def penalty (z : Transform G.A) : ℝ :=
  historyCost (Fintype.card Q) G.B z.cost

def shiftedPenalty (g : List ι) (z : Transform G.A) : ℝ :=
  historyCost (Fintype.card Q) G.B ((z.cost : ℝ) + g.length)

def payoff (d : Action ι Q T) (z : Transform G.A) : ℝ :=
  G.terminal d.word - G.penalty z -
    (G.fixedRows z).trialLoss G.grid (G.eval d.word) d.aux

def shiftedPayoff (g : List ι) (d : Action ι Q T) (z : Transform G.A) : ℝ :=
  G.terminal d.word - G.shiftedPenalty g z -
    (G.fixedRows (z.shift g)).trialLoss G.grid (G.eval d.word) d.aux

def optimized (σ : FiniteLaw (Transform G.A)) (v : List ι) : ℝ :=
  G.terminal v - σ.mean G.penalty - (G.rows σ).totalLoss G.grid (G.eval v)

/-- B.2.36. Against a fixed action, the history law changes only the
mean penalty and the moments occurring in the trial loss. -/
theorem payoff_mean (σ : FiniteLaw (Transform G.A)) (d : Action ι Q T) :
    σ.mean (G.payoff d) = G.terminal d.word - σ.mean G.penalty -
      (G.rows σ).trialLoss G.grid (G.eval d.word) d.aux := by
  unfold payoff fixedRows rows
  rw [FiniteLaw.mean_sub, FiniteLaw.mean_sub, FiniteLaw.mean_const,
    Rows.joint_trialLoss]

theorem shiftedPayoff_mean (σ : FiniteLaw (Transform G.A)) (g : List ι) (d : Action ι Q T) :
    σ.mean (G.shiftedPayoff g d) = G.terminal d.word - σ.mean (G.shiftedPenalty g) -
      ((G.rows σ).push (G.eval g)).trialLoss G.grid (G.eval d.word) d.aux := by
  unfold shiftedPayoff fixedRows
  rw [FiniteLaw.mean_sub, FiniteLaw.mean_sub, FiniteLaw.mean_const]
  congr 1
  exact (Rows.joint_trialLoss σ G.prior (fun z => G.outputs (z.shift g))
    G.grid (G.eval d.word) d.aux).symm

/-- B.2.37. The unreduced concatenation can only decrease this payoff. -/
theorem shiftedPayoff_le (hB : 0 < G.B) (g : List ι)
    (d : Action ι Q T) (z : Transform G.A) :
    G.shiftedPayoff g d z ≤ G.payoff d (z.shift g) := by
  have h : G.penalty (z.shift g) ≤ G.shiftedPenalty g z :=
    historyCost_mono _ hB (by exact_mod_cast z.shift_cost g)
  unfold shiftedPayoff payoff
  exact sub_le_sub (sub_le_sub le_rfl h) le_rfl

variable {G} {σ : FiniteLaw (Transform G.A)} {V : ℝ}

theorem optimized_ge (h : ∀ d : Action ι Q T, V ≤ σ.mean (G.payoff d)) (v : List ι) :
    V ≤ G.optimized σ v := by
  apply (G.rows σ).optimized_lower G.grid (G.eval v)
  intro d
  have hv := h ⟨v, d⟩
  rw [payoff_mean] at hv
  exact hv

/-- B.2.38. An averaged pure-strategy upper bound also holds after every
common shift, even at the full unreduced history costs. -/
theorem shifted_mean_le {I : Type*} [Fintype I] (ν : FiniteLaw I)
    (d : I → Action ι Q T) (hB : 0 < G.B)
    (h : ∀ z, ν.mean (fun i => G.payoff (d i) z) ≤ V)
    (σ : FiniteLaw (Transform G.A)) (g : List ι) :
    ν.mean (fun i => σ.mean (G.shiftedPayoff g (d i))) ≤ V := by
  rw [FiniteLaw.mean_comm]
  apply σ.mean_le
  intro z
  exact (ν.mean_mono fun i => G.shiftedPayoff_le hB g (d i) z).trans (h _)

variable (G) in
def shiftedGap (σ : FiniteLaw (Transform G.A)) (g : List ι) (d : Action ι Q T) : ℝ :=
  ((G.rows σ).push (G.eval g)).totalLoss G.grid (G.eval d.word) -
    ((G.rows σ).push (G.eval g)).trialLoss G.grid (G.eval d.word) d.aux

omit [DecidableEq Q] [Fintype Q] [Fintype R] in
lemma eval_append (g v : List ι) : G.eval (g ++ v) = G.eval v ∘ G.eval g := by
  funext x
  exact DFA.evalFrom_of_append _ _ _ _

/-- B.2.39. Pointwise loss of optimality before averaging the minimizing law.
The favorable term from ranks dropped in gu has already been discarded. -/
theorem shifted_gap_point [Nonempty R]
    (h : ∀ d : Action ι Q T, V ≤ σ.mean (G.payoff d))
    (g : List ι) (d : Action ι Q T) :
    G.shiftedGap σ g d ≤
      σ.mean (G.shiftedPayoff g d) - V +
      (σ.mean (G.shiftedPenalty g) - σ.mean G.penalty) +
      (terminalCost (G.price (g.length + d.word.length)) -
         terminalCost (G.price d.word.length)) := by
  have ho := optimized_ge h (g ++ d.word)
  have hpull := (G.rows σ).push_totalLoss G.grid (G.eval g) (G.eval d.word)
  change ((G.rows σ).push (G.eval g)).totalLoss G.grid (G.eval d.word) ≤
    (G.rows σ).totalLoss G.grid (G.eval d.word ∘ G.eval g) +
      2 * ((G.A.rank d.word : ℝ) - (univ.image (G.eval d.word ∘ G.eval g)).card) at hpull
  rw [← eval_append] at hpull
  change ((G.rows σ).push (G.eval g)).totalLoss G.grid (G.eval d.word) ≤
    (G.rows σ).totalLoss G.grid (G.eval (g ++ d.word)) +
      2 * ((G.A.rank d.word : ℝ) - G.A.rank (g ++ d.word)) at hpull
  have hr : (G.A.rank (g ++ d.word) : ℝ) ≤ G.A.rank d.word := by
    exact_mod_cast G.A.rank_append_le_right g d.word
  rw [optimized, terminal, List.length_append] at ho
  rw [shiftedGap, shiftedPayoff_mean, terminal]
  linarith

/-- B.2.40. The shifted gap comparison for a pair of ε-optimal laws.
The word g is chosen before the minimizing data are drawn. -/
theorem shifted_gap_mean [Nonempty R] {I : Type*} [Fintype I] (ν : FiniteLaw I)
    (d : I → Action ι Q T) (hB : 0 < G.B) {ε : ℝ}
    (hlo : ∀ d : Action ι Q T, V - ε ≤ σ.mean (G.payoff d))
    (hhi : ∀ z, ν.mean (fun i => G.payoff (d i) z) ≤ V + ε)
    (g : List ι) :
    ν.mean (fun i => G.shiftedGap σ g (d i)) ≤
      2 * ε + (σ.mean (G.shiftedPenalty g) - σ.mean G.penalty) +
      ν.mean (fun i =>
        terminalCost (G.price (g.length + (d i).word.length)) -
        terminalCost (G.price (d i).word.length)) := by
  have h := ν.mean_mono fun i => shifted_gap_point hlo g (d i)
  rw [FiniteLaw.mean_add, FiniteLaw.mean_add, FiniteLaw.mean_sub,
    FiniteLaw.mean_const, FiniteLaw.mean_const] at h
  linarith [shifted_mean_le ν d hB hhi σ g]

end TerminalGame

end Cerny.Phase
