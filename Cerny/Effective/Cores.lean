module

public import Cerny.Main
public import Cerny.Effective.Gauge
public import Cerny.Effective.Interfaces
public import Cerny.Effective.B.SmallSupport
public import Cerny.Effective.B.Fans
public import Cerny.Effective.B.Sparse
public import Cerny.Effective.B.PairChoice
public import Cerny.Effective.B.LargeSupport

/-!
# Explicit cores of the fan and sparse-law lemmas

Explicit forms of `Cerny.Fan.eventually_fans` and `Cerny.FastPair.eventually_sparse`
(Lemmas 9.6, 10.4). The statements are in `Cerny/Effective/Interfaces.lean`; the proofs go
through modified copies in `Cerny/Effective/Vendor/B/`. The explicit form of
`Cerny.Rowan.small_support` (§8) is `B.small_support_16`, used through
`B.large_support_core`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

/-- Explicit form of `Cerny.Fan.eventually_fans`. -/
theorem fans_explicit : ∃ K : ℕ, 0 < K ∧ FansExplicit.{u} K :=
  B.fans_explicit_proof

/-- Explicit form of `Cerny.FastPair.eventually_sparse`. -/
theorem sparse_explicit : ∃ K : ℕ, 0 < K ∧ SparseExplicit.{u} K :=
  B.sparse_explicit_proof

/-- Explicit form of `Cerny.FastPair.eventually_sparse` with a linear exponent. -/
theorem sparse_explicit_linear : ∃ K : ℕ, 0 < K ∧ SparseExplicitLinear.{u} K :=
  B.sparse_explicit_linear

end Cerny.Effective
