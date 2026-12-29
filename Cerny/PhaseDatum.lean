module

public import Cerny.PhasePacking
public import Cerny.SelectorColumn

/-!
# B.2. Terminal data and orbit columns

A fixed datum records integer counts on a spanning family of at most n
short tests. Equality of records forces equality of every reading in
the invariant space, including arbitrarily long pullbacks.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset

variable {ι Q R : Type*} [Fintype R] [Fintype Q] [DecidableEq Q]

def outputColumn (A : DFA ι Q) (v : List ι) (y q : Q) : ℝ :=
  flag (A.evalFrom q v = y)

def generator (A : DFA ι Q) (v : List ι) (p : List ι × Q) : Q → ℝ :=
  A.pullColumn p.1 (outputColumn A v p.2)

def testSpan (A : DFA ι Q) (v : List ι) (S : Finset (List ι × Q)) :
    Submodule ℝ (Q → ℝ) :=
  Submodule.span ℝ (generator A v '' (S : Set _))

/-- A set of short terminal tests chosen before the history shift. -/
structure Tests (A : DFA ι Q) (R : Type*) [Fintype R] (price : ℕ → ℝ) (E : ℝ) where
  size : Fintype.card R ≤ Fintype.card Q
  terminal : List ι
  affordable : price terminal.length ≤ 21 * E ^ 2
  good : Finset Q
  good_sub : good ⊆ A.fullImage terminal
  few : 100 * (A.fullImage terminal \ good).card ≤ Fintype.card R
  S : Finset (List ι × Q)
  slots : S ↪ Fin (Fintype.card Q)
  short : ∀ p ∈ S, p.1.length < Fintype.card Q ∧ p.2 ∈ good
  spans : ∀ y ∈ good, ∀ w : List ι,
    A.pullColumn w (outputColumn A terminal y) ∈ testSpan A terminal S

structure Datum (A : DFA ι Q) (R : Type*) [Fintype R] (price : ℕ → ℝ) (E B : ℝ)
    extends Tests A R price E where
  z : List ι
  length_z : z.length < 2 * B

variable {A : DFA ι Q} {price : ℕ → ℝ} {E B : ℝ}

namespace Tests

variable (d : Tests A R price E)

def space := testSpan A d.terminal d.S

def observation (X : R → Q) (p : List ι × Q) : Fin (Fintype.card Q + 1) :=
  digit d.size (fun r => A.evalFrom (A.evalFrom (X r) p.1) d.terminal) p.2

def encode (X : R → Q) : Record (Fintype.card Q) :=
  pack A.card_pos d.slots (fun p => d.observation X p.val)

lemma observation_real (X : R → Q) (p : List ι × Q) :
    ((d.observation X p).val : ℝ) = ∑ r, generator A d.terminal p (X r) :=
  digit_real _ _ _

/-- B.2.65. The record loss equals the sum of the tested squared deviations. -/
theorem loss_eq (X : R → Q) :
    recordLoss (d.encode X) =
      ∑ p ∈ d.S, ((∑ r, generator A d.terminal p (X r)) - 1) ^ 2 := by
  rw [encode, pack_loss, ← sum_coe_sort d.S]
  simp_rw [observation_real]

lemma get_eq {X Y : R → Q} (h : d.encode X = d.encode Y) {p : List ι × Q} (hp : p ∈ d.S) :
    ∑ r, generator A d.terminal p (X r) = ∑ r, generator A d.terminal p (Y r) := by
  have hh : d.observation X p = d.observation Y p :=
    congrFun (pack_injective A.card_pos d.slots h) ⟨p, hp⟩
  rw [← observation_real, ← observation_real, hh]

/-- B.2.66. Counts agree on the entire span of the tests. -/
theorem determines {X Y : R → Q} (h : d.encode X = d.encode Y)
    {f : Q → ℝ} (hf : f ∈ d.space) :
    ∑ r, f (X r) = ∑ r, f (Y r) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    exact d.get_eq h hp
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, sum_add_distrib, hx, hy]
  | smul a x _ hx => simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hx]

/-- B.2.67. Pullback by any word preserves the space. -/
theorem invariant (w : List ι) {f : Q → ℝ} (hf : f ∈ d.space) :
    A.pullColumn w f ∈ d.space := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    rw [generator, ← DFA.pullColumn_append]
    exact d.spans p.2 (d.short p hp).2 _
  | zero => rw [map_zero]; exact d.space.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact d.space.add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact d.space.smul_mem a hx

end Tests

namespace Datum

variable (d : Datum A R price E B)

def encode (X : R → Q) : Record (Fintype.card Q) :=
  d.toTests.encode fun r => A.evalFrom (X r) d.z

/-- B.2.68. Decoding may append any fixed suffix w after the recorded shift. -/
theorem determines_after {X Y : R → Q} (h : d.encode X = d.encode Y)
    (w : List ι) {f : Q → ℝ} (hf : f ∈ d.toTests.space) :
    ∑ r, f (A.evalFrom (X r) (d.z ++ w)) =
      ∑ r, f (A.evalFrom (Y r) (d.z ++ w)) := by
  simp_rw [DFA.evalFrom_of_append]
  exact d.toTests.determines (X := fun r => A.evalFrom (X r) d.z)
    (Y := fun r => A.evalFrom (Y r) d.z) h (d.toTests.invariant w hf)

end Datum

end Cerny.Phase
