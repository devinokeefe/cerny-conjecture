module

public import Cerny.PhaseStatProgram
public import Cerny.PhaseStatOptimal
public import Cerny.RecordsTerminal

/-!
# S2. Common chart families and statistical price certificates
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny.Stat

universe u

structure Window {ι : Type u} {n : ℕ} (A : DFA ι (Fin n)) (α δ : ℝ) where
  B : List ι
  H : ℕ
  b : ℕ
  d : ℕ
  d₀ : ℕ
  Ω : Type
  finite : Fintype Ω
  p : @FiniteLaw Ω finite
  W : Ω → List ι
  f : @Scale.FullInput n ι Ω finite A B H b d d₀ α δ p W

attribute [instance] Window.finite

structure Family (S : Sequence.{u}) (α δ x : ℝ) where
  chart : (i : ℕ) → Window (S.A i) α δ
  cost : S.Subcubic (fun i => (chart i).b)
  density : Tendsto (fun i => ((S.A i).rank (chart i).B : ℝ) / S.n i) atTop (𝓝 x)
  bounds : S.RecordBounds
  positive : 0 < x
  room : 0 < δ

variable {S : Sequence.{u}} {α δ x : ℝ}

def Family.subseq (F : Family S α δ x) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    Family (S.subseq φ hφ) α δ x where
  chart i := F.chart (φ i)
  cost := Tendsto.comp F.cost hφ.tendsto_atTop
  density := F.density.comp hφ.tendsto_atTop
  bounds := F.bounds.subseq hφ
  positive := F.positive
  room := F.room

/-- The same deterministic lists are optimal for one fixed multiplier and
reach a positive limiting expected density at subcubic charge. -/
structure Certificate (F : Family S α δ x) (P y : ℝ)
    (L : (i : ℕ) → List (List (S.Letter i))) : Prop where
  price : 1 ≤ P
  positive : 0 < y
  optimal : ∀ i, (F.chart i).f.program.Optimal (P / (S.n i : ℝ) ^ 2) (L i)
  cost : S.Subcubic (fun i => charge (F.chart i).b (L i))
  density : Tendsto (fun i => (F.chart i).f.program.rank (L i) / S.n i) atTop (𝓝 y)
  replay : Tendsto (fun i => P / (S.n i : ℝ) ^ 2 *
    (((F.chart i).b : ℝ) + charge (F.chart i).b (L i)) / S.n i) atTop (𝓝 0)

end Cerny.Stat
