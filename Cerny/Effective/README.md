# An explicit rate for the subcubic bound

The files in this folder prove an explicit form of `Cerny.uniformSubcubic`. They add new
files only. `Cerny.lean` imports `Cerny.Effective.Main`, so `lake build Cerny`, the strict
audit and the kernel replay cover them.

## Main statements

Both theorems are in [Main.lean](Main.lean).

```lean
theorem Cerny.Effective.rate :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
      A.Synchronizing →
        (A.resetThreshold : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log (Real.log n)

theorem Cerny.Effective.effective_subcubic :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ n : ℕ, huge c ε ≤ n →
      ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
        A.Synchronizing → (A.resetThreshold : ℝ) ≤ ε * (n : ℝ) ^ 3
```

Here `huge c ε = exp (exp (c/ε))` ([Gauge.lean](Gauge.lean)). The first theorem follows
from the second with `ε = c / log log n`, and from `DFA.resetThreshold_le_cube` for small `n`.
Both depend only on `propext`, `Classical.choice` and `Quot.sound`.

## How the proof relates to `Cerny.uniformSubcubic`

The proof follows O'Keefe's argument. It changes three things.

* Each step that passes to a subsequence or uses `∀ᶠ n` is stated at one size `n`, with
  explicit size conditions.
* The limit rank profile is replaced by a finite plateau lemma at one size (`C1/`).
* Some of his uniform lemmas hide their constants behind `∃`. Modified copies of those files
  (`Vendor/`) name the constants. Each size threshold has the form
  `big K s = exp ((K/s)^K)`, and the cascade bounds all of them by one `huge c ζ`.

His finite lemmas are imported and used unchanged.

## Files

| Path | Contents |
| --- | --- |
| `Main.lean` | `rate`, `effective_subcubic`, and `record_exclusion` (no large strict records) |
| `Gauge.lean` | The gauges `expo`, `big`, `huge` and how they compose |
| `Records.lean` | `record_step`: a slow automaton gives a strict record of comparable size |
| `CaseB.lean`, `A/` | Case B with explicit constants: `flat_drop` |
| `LocalDrop.lean`, `Interfaces.lean`, `Cores.lean` | Explicit forms of uniform lemmas (local drop, fans, sparse law, small support) |
| `B/` | Fans, the sparse law, the stopped product, pair choices and large support at one size |
| `Plateau.lean`, `C1/` | The rank profile at one size and the finite plateau lemma: windows, integer ratios, the terminal price, the chart below `n^2` |
| `C2/` | The first chart, few cheap returns, the mixer and the early loss at one size |
| `CaseAData.lean`, `CaseA.lean`, `Assembly.lean` | Case A at one size |
| `Cascade.lean`, `CaseAFinal.lean` | The parameter cascade and `caseA_exclusion` |
| `Vendor/` | Modified copies of his files, listed below |

## Modified copies

Each copy uses the namespace `Cerny.Effective.X` in place of `Cerny.X`. Its module docstring
states what changed. Unchanged public declarations are used from the original. Unchanged
private helpers are copied where a changed proof needs them.

* `Vendor/A/`: copies of the files with the same name: `Chart`, `ChartCost`, `ChartLimit`,
  `ChartLowGrowth`, `ChartPhase`, `ChartPhasePhysical`, `ChartStart`, `ChartWindow`,
  `CorrectionBound`, `CorrectionLedger`, `CorrectionLocal`, `LocalDrop`, `LocalInput`,
  `LocalPhase`, `LocalSeed`, `PhaseBound`, `Selector`, `SelectorPhaseScale`,
  `SelectorReady`, `SelectorScale`, `SelectorWord`. Also one declaration each of
  `FanSparseChart` (in `FanSparseChart`) and `FanSparseLimit` (in `FanSparseScale`).
* `Vendor/B/`: copies of `FanLimit`, `FanPoly`, `PhaseFastPair`, `RecordsRouteTime`,
  `RowanEnvelope`, `RowanFinite`, `RowanIterate`, `RowanPhysical`, `RowanSmall`,
  `RowanTrial`, `RowanWindow`.
* `Vendor/C/`: copies of `PhaseModelWindow`, `RecordsModelLarge`.
* `Vendor/C2/`: single-size rewrites of sequence arguments:

  | Copy | Originals |
  | --- | --- |
  | `AmplifyAt` | `RecordsMarkIterate` |
  | `AnchorAt` | `CorrectionScaleAnchor`, `CorrectionScaleFirst`, `CorrectionScaleGeometry`, `RecordsPowers` |
  | `ChartOne` | `CorrectionScalePoint`, `CorrectionScaleCommon`, `PhaseUniform`, `PhaseUniformCost`, `RecordsRouteLaw`, `RecordsFullResult` |
  | `DiffuseAt` | `PhaseDiffuseRoute`, `PhaseDiffuseResult`, `PhaseDiffuseSequence` |
  | `HighAt` | `RecordsMarkResult`, `PulseResult`, `RecordsWeightResult` |
  | `MarkAt` | `MarkerGrowth`, `RecordsMarkReady`, `RecordsMarkJump` |
  | `PulseAt` | `PulseSetup`, `PulseGate`, `RecordsMarkIterate` |
  | `WeightAt` | `PhaseWeightBase`, `RecordsWeightCalibration` |

## Checks

```sh
lake build --wfail Cerny
python3 audit.py --strict --replay
lake env leanchecker Cerny.Effective
```

To print the axioms, run `#print axioms Cerny.Effective.rate` in a file that imports
`Cerny.Effective.Main`.
