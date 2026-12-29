# A uniform subcubic bound for synchronizing automata

For every real ε > 0 there is an N such that every synchronizing complete deterministic automaton with n ≥ N states has a reset word of length at most εn³. The same N works for **every finite alphabet**. A reset word sends all states to a single state, and length counts letters.

This little-o estimate leaves open both a fixed exponent saving and a quadratic bound.

[Read the manuscript (PDF)](manuscript/subcubic-reset-thresholds.pdf) · [LaTeX sources](manuscript/latex)

## Check the statement

* [Cerny.exists_short_reset](Cerny/Theorems.lean) states the theorem directly in terms of a common word. [Cerny.uniformSubcubic](Cerny/Theorems.lean) states it in terms of the minimum reset length. Neither takes an outstanding mathematical assumption.
* [Basic.lean](Cerny/Basic.lean) defines synchronization and reset length. [Targets.lean](Cerny/Targets.lean) gives the order of quantifiers.
* [Direct.short_reset](verification/Direct.lean) derives the statement with an arbitrary finite state type, a transition function and `List.foldl`. It works even for an infinite alphabet by using just the letters of a given reset word.

## Reproduce the checks

The project uses Lean 4.35.0 and Mathlib v4.35.0. The manifest pins the dependency revisions. With `elan` and Python 3 installed, run these commands in the repository root.

```sh
lake exe cache get
lake build Cerny
lake env lean -DwarningAsError=true verification/Direct.lean
python3 audit.py --strict
```

The first command fetches precompiled Mathlib dependencies. The local development builds from source. The direct check prints the axioms used by the two main theorems and the transition-function version. The expected list for each is `[propext, Classical.choice, Quot.sound]`.

The strict audit scans the project sources, builds the index and inspects declarations and transitive axiom dependencies in all 808 project modules. The audit writes its report to `GAPS.md`.

## Proof outline

The proof reduces a hypothetical failure to a sequence of automata with unusually long reset times. It studies how the minimum attainable rank changes as the word-length budget grows. The final step uses a linear interpolation argument that applies across all rank ratios.
