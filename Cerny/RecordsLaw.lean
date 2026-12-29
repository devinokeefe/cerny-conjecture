module

public import Cerny.FiniteLaw
public import Cerny.Basic
public import Mathlib.Tactic.Positivity

/-!
# Part 1.4. Finite word laws

The random words are indexed by arbitrary finite sample spaces. Repetitions
in a menu are permitted. Products of sample laws realize concatenation of
independent words.
-/

@[expose] public section

noncomputable section

namespace Cerny.FiniteLaw

variable {Ω σ τ : Type*} [Fintype Ω] [Fintype σ] [Fintype τ]

theorem sum_flag_eval (x : σ) (g : σ → ℝ) :
    ∑ y, flag (x = y) * g y = g x := by
  rw [Finset.sum_eq_single x]
  · simp [flag]
  · intro y _ hy
    simp [flag, Ne.symm hy]
  · simp

theorem sum_flag_self (x : σ) : ∑ y, flag (x = y) = 1 := by
  simpa using sum_flag_eval x (fun _ => 1)

def point (x : σ) : FiniteLaw σ where
  wt y := flag (x = y)
  nonneg _ := flag_nonneg _
  sum_eq_one := sum_flag_self _

@[simp] theorem mean_point (x : σ) (f : σ → ℝ) : (point x).mean f = f x :=
  sum_flag_eval _ _

/-- Average the kernel rows against the input law. -/
def mixture (d : FiniteLaw Ω) (P : Ω → FiniteLaw σ) : FiniteLaw σ where
  wt y := d.mean fun i => (P i).wt y
  nonneg _ := d.mean_nonneg fun i => (P i).nonneg _
  sum_eq_one := by
    rw [← d.mean_sum Finset.univ (fun y i => (P i).wt y)]
    simp only [sum_eq_one, mean_const]

theorem wt_mixture (d : FiniteLaw Ω) (P : Ω → FiniteLaw σ) (y : σ) :
    (d.mixture P).wt y = d.mean (fun i => (P i).wt y) := rfl

theorem mean_mixture (d : FiniteLaw Ω) (P : Ω → FiniteLaw σ) (f : σ → ℝ) :
    (d.mixture P).mean f = d.mean (fun i => (P i).mean f) := by
  change (∑ y, (d.mean fun i => (P i).wt y) * f y) =
    d.mean (fun i => ∑ y, (P i).wt y * f y)
  rw [d.mean_sum Finset.univ (fun y i => (P i).wt y * f y)]
  simp only [mean_mul]

/-- Push a finite law through a deterministic map. -/
def transport (d : FiniteLaw Ω) (f : Ω → σ) : FiniteLaw σ :=
  d.mixture fun i => point (f i)

theorem wt_transport (d : FiniteLaw Ω) (f : Ω → σ) (y : σ) :
    (d.transport f).wt y = d.mean (fun i => flag (f i = y)) := rfl

theorem mean_transport (d : FiniteLaw Ω) (f : Ω → σ) (g : σ → ℝ) :
    (d.transport f).mean g = d.mean (fun i => g (f i)) := by
  simp only [transport, mean_mixture, mean_point]

theorem wt_transport_id (d : FiniteLaw Ω) (y : Ω) :
    (d.transport id).wt y = d.wt y := by
  rw [wt_transport, mean, Finset.sum_eq_single y]
  · simp [flag]
  · intro z _ hz
    simp [flag, hz]
  · simp

def uniformOn [DecidableEq σ] (S : Finset σ) (hs : S.Nonempty) : FiniteLaw σ where
  wt y := if y ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg _ := by split <;> positivity
  sum_eq_one := by
    have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
    rw [← Finset.sum_filter]
    simp [hc]

theorem mean_uniformOn [DecidableEq σ] (S : Finset σ) (hs : S.Nonempty) (f : σ → ℝ) :
    (uniformOn S hs).mean f = (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x := by
  simp only [mean, uniformOn, ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
  simp

end Cerny.FiniteLaw

namespace DFA

open Cerny

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] (A : DFA α σ)
variable {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]

def wordLaw (d : FiniteLaw Ω) (W : Ω → List α) (a : FiniteLaw σ) : FiniteLaw σ :=
  d.mixture (fun i => a.transport (fun x => A.evalFrom x (W i)))

theorem wt_wordLaw (d : FiniteLaw Ω) (W : Ω → List α) (a : FiniteLaw σ) (y : σ) :
    (A.wordLaw d W a).wt y =
      d.mean (fun i => a.mean (fun x => flag (A.evalFrom x (W i) = y))) := rfl

theorem mean_wordLaw (d : FiniteLaw Ω) (W : Ω → List α) (a : FiniteLaw σ) (f : σ → ℝ) :
    (A.wordLaw d W a).mean f =
      d.mean (fun i => a.mean (fun x => f (A.evalFrom x (W i)))) := by
  simp only [wordLaw, FiniteLaw.mean_mixture, FiniteLaw.mean_transport]

theorem wt_wordLaw_nil (d : FiniteLaw Ω) (a : FiniteLaw σ) (y : σ) :
    (A.wordLaw d (fun _ => []) a).wt y = a.wt y := by
  change (d.mean fun _ => (a.transport id).wt y) = _
  rw [FiniteLaw.mean_const, FiniteLaw.wt_transport_id]

theorem wt_wordLaw_append (d : FiniteLaw Ω) (e : FiniteLaw Λ)
    (U : Ω → List α) (V : Λ → List α) (a : FiniteLaw σ) (y : σ) :
    (A.wordLaw (d.prod e) (fun ij => U ij.1 ++ V ij.2) a).wt y =
      (A.wordLaw e V (A.wordLaw d U a)).wt y := by
  simp only [wt_wordLaw, FiniteLaw.mean_prod, mean_wordLaw, evalFrom_of_append]
  exact d.mean_comm e _

/-- The same random word moves both inputs, and all output coordinates
satisfy the domination simultaneously. -/
def WordComparison (L : ℕ) (c : ℝ) : Prop :=
  ∀ a b : FiniteLaw σ, ∃ (Ω : Type v) (_ : Fintype Ω) (d : FiniteLaw Ω) (W : Ω → List α),
    (∀ i, (W i).length ≤ L) ∧
      ∀ y, c * (A.wordLaw d W b).wt y ≤ (A.wordLaw d W a).wt y

end DFA
