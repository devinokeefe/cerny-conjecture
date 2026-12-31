# Reading the formal proof

The target is Theorem 1.1 of the [manuscript](manuscript/subcubic-reset-thresholds.pdf).
For every ε > 0, a single lower cutoff on the number of states works
for all finite alphabets and all synchronizing complete automata.
There is no connectedness or letter-rank hypothesis in the conclusion.

## Check the statement without importing Mathlib

[IntegerWordBound.lean](Cerny/IntegerWordBound.lean) is a standalone
statement using only Lean core. It uses finite sets of numbered states
and letters, a total transition function and the left fold of a list.
The condition on the input word and the condition on the output word
use exactly the same definition of a reset. The second condition also
requires that d times the word length be at most n³.

The parameter d ranges over all positive integers. The threshold N comes
before the alphabet size k and the transition function. To recover the
bound at any real ε > 0, take d > 1/ε. Conversely one may apply the
real version at ε = 1/d. The proof of
`uniformSubcubic_iff_integerWordBound` in [Extremal.lean](Cerny/Extremal.lean)
also justifies the change from numbered letters to arbitrary finite
alphabets. The proof of `integerWordBound` is in [Main.lean](Cerny/Main.lean).

## Three related formulations

1. **Transitions and words.** Start with [`Direct.short_reset`](verification/Direct.lean).
   The statement uses only a finite type of states, a transition function
   and the left fold of a list. A given synchronizing word certifies that
   the automaton is synchronizing. Indexing the alphabet by the positions
   of this word even permits an infinite ambient alphabet. Applying the
   [finite-state word theorem](Cerny/Main.lean) at ε/2 gives a strict
   inequality. In Lean, use `Cerny.exists_short_reset_finite` for a
   Mathlib DFA whose states have their own type. The
   [reindexing equivalence](Cerny/RecordsWording.lean) handles the
   change of state type once.
2. **Minimum length.** [`DFA.IsReset` and `DFA.resetThreshold`](Cerny/Basic.lean)
   use all starting states. A Mathlib DFA carries an initial state and an
   accepting set, but neither enters these definitions. The value assigned
   to a nonsynchronizing automaton is immaterial because
   [`UniformSubcubic`](Cerny/Targets.lean) requires synchronization.
   [`uniformSubcubic` and `exists_short_reset`](Cerny/Main.lean) prove the
   minimum-length and common-word formulations.
3. **Maximum over alphabets.** [`Extremal.lean`](Cerny/Extremal.lean)
   defines `maxResetThreshold n`, the paper's Rₙ. Every threshold is
   bounded by n³ by the [pair argument](Cerny/RecordsStrict.lean).
   Restricting the alphabet to the positions of a *shortest* reset word
   preserves its threshold. This makes it possible to maximize over
   alphabets `Fin k` of every size. The maximum is attained for n > 0
   and is set to zero at n = 0. The equivalence
   `uniformSubcubic_iff_max` is proved before either side is established.
   [`Main.lean`](Cerny/Main.lean) then proves the little-o, limit and
   limsup statements.

## Follow the contradiction

Read [`Cerny.uniformSubcubic`](Cerny/Main.lean) first. Its short proof
chooses a sequence `A` and a chart `r`. It then supplies all the arguments
of [`Model.exclude`](Cerny/RecordsModelResult.lean). The following steps
explain where those arguments come from.

### 1. A counterexample would force an interior drop

[Strong reduction](Cerny/RecordsSink.lean) and
[strict records](Cerny/RecordsStrict.lean) give a sequence with a fixed
positive cubic lower bound and large classes of every congruence other than equality.
The [rank product](Cerny/RecordsProduct.lean) and
[iteration](Cerny/RecordsIteration.lean) constrain the limiting minimum
rank at word lengths nˣ. See §§2–3 of the manuscript for the rank argument.

[`Sequence.FlatProfile`](Cerny/Targets.lean) means that **one** limit
works at every rational exponent strictly between 2 and 3. This is
the case called B in the code. [`phaseBound`](Cerny/PhaseBound.lean)
and [`correctionBound`](Cerny/CorrectionBound.lean) together give the
priced obstruction [`pricedExclusion`](Cerny/CaseB.lean).
[`RecordsFlat.lean`](Cerny/RecordsFlat.lean) applies it to rule out
the flat profile. [`RecordsDrop.lean`](Cerny/RecordsDrop.lean) locates
an interior drop. [`caseASequence_of_not_uniformSubcubic`](Cerny/CaseASequence.lean)
retains the profile and the word images on a single sequence.

### 2. Many or few maps on the first interval

For a word B, [`DFA.orderedReturns`](Cerny/CaseAOrdered.lean) counts
functions on the image QB. The value at each input matters, even for
two functions with the same image. The length budget applies to the
word that precedes the final B.

* [`CaseASequence.no_large`](Cerny/RecordsMarkResult.lean) rules out
  high growth at a fixed interior exponent, using the
  [partition and list argument](Cerny/PulseResult.lean). This is the
  role of §§10–11.
* [`CaseASequence.small_returns`](Cerny/CaseALow.lean) obtains one
  positive exponent saving for both the log count and the loss of
  every return at that exponent. The proof takes a subsequence of
  failures before applying the dichotomy. The saving may depend on
  the chosen interior exponent.
* [`SmallReturns.preTwo`](Cerny/CaseALargeSupport.lean) supplies
  an image defined by a word below the quadratic scale. The data
  include a [common selector](Cerny/RecordsStopResult.lean) and
  the [support estimate](Cerny/RowanResult.lean) proved using a
  stopped product. These are the data called `r` in the main proof.

### 3. Incompatible dimension bounds on that image

| Argument of `Model.exclude` | What the argument provides |
| --- | --- |
| [`Four.ordered_transfer`](Cerny/FourTransferResult.lean) | A bound on the log count at the shorter scale. The statement applies to every rank ratio despite the namespace. |
| [`Model.insertion`](Cerny/PhaseModelInsertion.lean) | Laws of prefixes and suffixes with a small change in the observations on inserting a short word. |
| [`Model.prepared`](Cerny/CaseAModelPrepared.lean) | A nonzero invariant row space with the required support, dispersion and vanishing conditions. |
| [`Model.bound`](Cerny/ModelResult.lean) | A finite comparison of the [lower dimension estimate](Cerny/ModelChoose.lean) with the [upper estimate](Cerny/ModelUpper.lean) on the same sample. |

The [finite hypotheses](Cerny/RecordsModelFrame.lean) are collected in
`Model.Frame`. [`Model.Bound`](Cerny/ModelBound.lean) spells out the
numerical inequality. [`Model.exclude`](Cerny/RecordsModelResult.lean)
chooses the scales and applies these bounds on the same chart. This
explains why the implications in the intermediate lemmas leave no
extra hypothesis in the final theorem.

## How the two proofs differ

The manuscript first proves Theorem 8.1 as a common obstruction to
a small loss and a small number of maps. It applies this obstruction
both to a flat profile in §9 and to the first interval in §§10–12.
The formal proof excludes the flat profile directly by finite coding.
In the remaining case it uses the stopped product to force large
support **before** applying interpolation. The manuscript presents
interpolation first. The statements of the main theorem agree.
Checking the Lean proof does not certify each step of the prose proof.

The following lookup table pairs three tools from the manuscript with
the corresponding uses in the formal argument. The finite hypotheses
and the constants can differ.

| Manuscript | Where to look in Lean |
| --- | --- |
| Lemma 2.5, short spans | [Row spans](Cerny/CorrectionRows.lean) and [column spans](Cerny/SelectorColumn.lean). The [short tests for the fitted coefficients](Cerny/ModelOrbit.lean) use the row version. |
| Lemma 2.6, comparing fibre sizes | [Stable rank ratios](Cerny/RecordsIntegral.lean) and [the mixer estimate](Cerny/RowanRatio.lean). [Taking limits](Cerny/RowanRaw.lean) yields the integrality conclusion. |
| Lemma 8.2, information in adaptive observations | [Conditional gain along a stopped path](Cerny/RowanInformation.lean) and the [lower bound on the information in a record](Cerny/RowanCharge.lean). |

In source comments A denotes the interior-drop case, B the flat case,
G the high-count alternative and L the low-count alternative. Numbered
labels in module headings refer to the development's internal argument
order. Use the section references above to compare with the manuscript.

## Imports and checks

Import `Cerny.Main` for the unrestricted theorem.
[`Cerny.Theorems`](Cerny/Theorems.lean) also exports auxiliary reductions
for particular ratios. [`Cerny.lean`](Cerny.lean) indexes the entire
library, including the auxiliary arguments. The [strict audit](audit.py)
checks coverage of every source module. The [library inspector](Audit.lean)
follows references in the types and values of all declarations, including
private ones. The transition-function check uses Lean’s axiom collector.
The [README](README.md) gives the commands for an additional kernel
replay.

## Offline reader

Run the following command at the project root after fetching the Mathlib cache.

```sh
python3 tools/reader/build.py
```

Open `.lake/proof-reader.html` in a browser. No server or network connection
is required to read it. Start with `Cerny.uniformSubcubic` and follow
**Depends on** to see the input lemmas, or select **Full file** to see
the hypotheses surrounding a declaration. Press `/` to search.

The [extractor](tools/reader/Graph.lean) obtains references in types and
values from the compiled Lean environment. The [builder](tools/reader/build.py)
combines them with the source text and the [HTML template](tools/reader/template.html).
The reader omits external libraries and self-references. Some names generated
by Lean lack source ranges. In that case the reader shows a contributing file.
Use the strict audit and kernel replay above to check the proofs.
