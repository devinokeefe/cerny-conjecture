module

public import Cerny.PhaseMinimax
public import Cerny.PhaseRowanReadout
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Rowan. Dual description of clipping

A pure minimizing choice consists of one suffix h and a discard set
for each possible draw of the independent final mixer. A label discarded
before the draw is charged at the clipping level. Exposing the draw does
not change the common suffix. The maximizing prefixes remain independent
of the suffix, the initial prior and the mixer.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open scoped Classical

universe u v

/-- Words through a fixed physical length. -/
abbrev Words (ι : Type u) (b : ℕ) := {v : List ι // v.length ≤ b}

scoped instance finiteWords (ι : Type u) [Finite ι] (b : ℕ) :
    Fintype (Words ι b) := (List.finite_length_le ι b).fintype

scoped instance nonemptyWords (ι : Type u) (b : ℕ) : Nonempty (Words ι b) :=
  ⟨⟨[], Nat.zero_le _⟩⟩

/-- A pure suffix choice. -/
abbrev Suffix (ι : Type u) (Λ : Type v) (n b : ℕ) :=
  Words ι b × (Λ → Finset (Fin n))

/-- A nonnegative loss evaluated after one fresh mixer draw. -/
structure ClipGame (ι : Type u) (Λ : Type v) [Fintype Λ] (n : ℕ) where
  law : FiniteLaw Λ
  T : Finset (Fin n)
  cost : List ι → Λ → Fin n → ℝ
  nonneg : ∀ v i x, 0 ≤ cost v i x

namespace ClipGame

variable {ι : Type u} {Λ : Type v} [Fintype Λ] {n a b B : ℕ}
    (G : ClipGame ι Λ n) {δ E : ℝ}

def score (δ : ℝ) (v : List ι) (D : Λ → Finset (Fin n)) :=
  G.law.mean (fun i => ∑ x ∈ G.T, if x ∈ D i then δ else G.cost v i x)

def Bounded (E : ℝ) (B : ℕ) : Prop :=
  ∀ v : List ι, v.length ≤ B →
    G.law.mean (fun i => ∑ x ∈ G.T, G.cost v i x) ≤ E

theorem score_nonneg (hδ : 0 ≤ δ) (v : List ι) (D : Λ → Finset (Fin n)) :
    0 ≤ G.score δ v D := by
  apply G.law.le_mean
  intro i
  exact Finset.sum_nonneg fun x _ => ite_nonneg hδ (G.nonneg v i x)

theorem score_empty (h : G.Bounded E B) (hv : a ≤ B) (v : Words ι a) (δ : ℝ) :
    G.score δ v.val (fun _ => ∅) ≤ E := by
  simpa only [score, Finset.notMem_empty, ite_false] using h _ (v.property.trans hv)

def payoff (δ : ℝ) (z : Words ι a) (h : Suffix ι Λ n b) : ℝ :=
  G.score δ (z.val ++ h.1.val) h.2

variable [Finite ι]

structure Saddle (δ : ℝ) (a b : ℕ) where
  first : FiniteLaw (Words ι a)
  last : FiniteLaw (Suffix ι Λ n b)
  value : ℝ
  lower : ∀ h : Suffix ι Λ n b, value ≤ first.mean (fun z => G.payoff δ z h)
  upper : ∀ z : Words ι a, last.mean (fun h => G.payoff δ z h) ≤ value

/-- R1.1. Finite minimax gives both the common prefix and the
distribution on suffixes with contingent discard sets. -/
theorem saddle_exists (δ : ℝ) (a b : ℕ) : Nonempty (G.Saddle δ a b) := by
  obtain ⟨p, q, h⟩ := Phase.finite_minimax
    (fun v : Suffix ι Λ n b => fun z : Words ι a => G.payoff δ z v)
  refine ⟨⟨q, p, p.mean (fun v => q.mean (fun z => G.payoff δ z v)), ?_, ?_⟩⟩
  · intro v
    rw [p.mean_comm]
    exact q.mean_le fun z => h v z
  · intro z
    exact p.le_mean fun v => h v z

end ClipGame

end Cerny.Rowan
