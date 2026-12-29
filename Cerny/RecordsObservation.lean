module

public import Cerny.PhaseStatRow
public import Cerny.RecordsFullInput

/-!
# S2. Observation at the end of a short trajectory

The output law V is independent of the initial random set T. The
rank test in the final field is deterministic. It applies to every
command whose corresponding return on the full image fits the cutoff.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Stat

universe u

variable {n : ℕ} {ι : Type u} {Ω Λ Ξ : Type} [Fintype Ω] [Fintype Λ] [Fintype Ξ]

structure Observation (A : DFA ι (Fin n)) (B h : List ι) (d E L : ℕ)
    (τ q M p C : ℝ) (t : FiniteLaw Ω) (T : Ω → Finset (Fin n))
    (e : FiniteLaw Λ) (V : Λ → List ι) (μ : Fin n → ℝ) : Prop where
  short : h.length ≤ L
  room : ∀ i, (V i).length ≤ L
  subset : A.fullImage h ⊆ A.fullImage B
  rank : A.rank B - A.rank h ≤ d
  floor : ∀ x ∈ A.fullImage h, 1 - τ ≤ μ x
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = A.rank B
  prob : ∀ x y, e.prob (fun i => A.evalFrom x (V i) = y) ≤ μ y / A.rank B + (n : ℝ)^(-12:ℝ)
  missing : ∀ i, (A.fullImage h \ A.act (A.fullImage B) (V i)).card ≤ E
  deviation : ∑ x, |occupancy (t.prod e) (fun i => A.act (T i.1) (V i.2)) x - q * μ x| ≤ M
  loss : ∀ w : List ι, A.rank B - A.rank (h ++ w ++ B) ≤ d →
    mass t T - mass (t.prod e) (fun i => A.act (T i.1) (V i.2 ++ w)) ≤ p * (C + w.length)

/-- The rank price after a single random return and a deterministic
word. The final readout B is needed only in the rank test. -/
def AppendLoss (A : DFA ι (Fin n)) (B : List ι) (b d : ℕ) (p : ℝ)
    (t : FiniteLaw Ω) (T : Ω → Finset (Fin n)) (a : FiniteLaw Ξ) (W : Ξ → List ι) : Prop :=
  ∀ v : List ι, A.rank B - (A.act (A.fullImage B) (v ++ B)).card ≤ d →
    mass t T - mass (t.prod a) (fun i => A.act (T i.1) ((W i.2 ++ B) ++ v)) ≤
      p * (v.length + 3 * (b : ℝ))

end Cerny.Scale
