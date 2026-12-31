# A uniform subcubic bound for synchronizing automata

For every real ε > 0 there is an N such that every synchronizing complete deterministic automaton with n ≥ N states has a reset word of length at most εn³. The same N works for **every finite alphabet**. A reset word sends all states to a single state, and length counts letters.

This little-o estimate leaves open both a fixed exponent saving and a quadratic bound.

[Read the manuscript (PDF)](manuscript/subcubic-reset-thresholds.pdf) · [LaTeX sources and build instructions](manuscript/README.md) · [Guide to the Lean proof](PROOF_GUIDE.md) · [Offline proof reader](PROOF_GUIDE.md#offline-reader)

## Check the statement

* [IntegerWordBound](Cerny/IntegerWordBound.lean) states the claim in 5 lines using only Lean core. For every positive integer d, a single cutoff works for the inequality d · length ≤ n³. [Extremal.lean](Cerny/Extremal.lean) proves the equivalence with the real ε formulation. [Cerny.integerWordBound](Cerny/Main.lean) proves it.
* [Cerny.exists_short_reset](Cerny/Main.lean) states the theorem directly in terms of a common word. [Cerny.uniformSubcubic](Cerny/Main.lean) states it in terms of the minimum reset length. [Cerny.exists_short_reset_finite](Cerny/Main.lean) accepts an arbitrary finite type of states. All three are unconditional.
* [Cerny.maxResetThreshold_isLittleO](Cerny/Main.lean) states the result for the [maximum reset threshold](Cerny/Extremal.lean) over all alphabet sizes. The same file proves convergence of the normalized maximum to zero and identifies its limsup.
* [Basic.lean](Cerny/Basic.lean) defines synchronization and reset length. [Targets.lean](Cerny/Targets.lean) gives the order of quantifiers.
* [Direct.short_reset](verification/Direct.lean) derives the statement with an arbitrary finite state type, a transition function and `List.foldl`. It works even for an infinite alphabet by using just the letters of a given reset word.

Use `import Cerny.Main` for the library results. The transition-function check is a separate file. The original import `Cerny.Theorems` continues to work.

## Reproduce the checks

The toolchain is Lean 4.35.0 with Mathlib v4.35.0. The [manifest](lake-manifest.json) pins all dependency revisions. With Git, elan and Python 3 installed, run the following at the repository root.

```sh
lake exe cache get
lake build Cerny
python3 audit.py --strict
```

The first command fetches the Mathlib cache. The second compiles the project from source. The strict audit also builds the library if necessary. It checks all 811 library modules, compiles the direct word theorem with warnings treated as errors and writes a report to `GAPS.md`. It saves a local snapshot of the checked inputs in `.audit-snapshots/`.

[Audit.lean](Audit.lean) loads complete declaration bodies and follows each reference in their types and values, including through dependencies outside this project. It reports any project axiom and any use of an axiom outside the standard list. The direct check separately uses `Lean.collectAxioms`.

To check the transition-function version separately after the build, run

```sh
lake env lean -DwarningAsError=true verification/Direct.lean
```

The expected axiom list for each displayed result is `[propext, Classical.choice, Quot.sound]`. For a separate kernel check, replay the compiled library and its imports in a fresh environment.

```sh
lake env leanchecker --fresh Cerny
```

Equivalently, `python3 audit.py --strict --replay` runs the strict checks and then the replay. This uses the Lean kernel shipped with the pinned toolchain.

## Proof outline

The proof reduces a hypothetical failure to a sequence of automata with unusually long reset times. It studies how the minimum attainable rank changes as the word-length budget grows. The final step uses a linear interpolation argument that applies across all rank ratios.

The proof of [`Cerny.uniformSubcubic`](Cerny/Main.lean) brings together the following results.

| File | Role in the proof |
| --- | --- |
| [CaseB.lean](Cerny/CaseB.lean) | Rules out a constant limiting rank density between the quadratic and cubic scales. |
| [CaseALow.lean](Cerny/CaseALow.lean) | Bounds the number of ordered maps on the first rank interval and obtains an image defined by a short word. |
| [FourTransferResult.lean](Cerny/FourTransferResult.lean) | Transfers the bound on the number of ordered maps to the scale used for interpolation. |
| [CaseAModelPrepared.lean](Cerny/CaseAModelPrepared.lean) | Constructs the row space and verifies the hypotheses needed for interpolation. |
| [ModelResult.lean](Cerny/ModelResult.lean) | Proves the finite interpolation bound. |
| [RecordsModelResult.lean](Cerny/RecordsModelResult.lean) | Combines these estimates to rule out a counterexample for every rank ratio. |
