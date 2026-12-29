module

public import Cerny.FiniteLaw
public import Mathlib.Topology.Sion
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# B.2. Approximate minimax with infinitely many minimizing actions

The maximizing player has finitely many actions. Each minimizing action
gives a real payoff vector. No topology, bounded box, or extremum is assumed
on the set of minimizing actions. A finite subcover is chosen first,
then Mathlib's Sion minimax theorem applies on two finite simplices.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

def lawSet (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

lemma lawSet_single [DecidableEq I] (i : I) :
    Pi.single i (1 : ℝ) ∈ lawSet I := by
  constructor
  · intro j
    by_cases h : j = i
    · simp [h]
    · simp [Pi.single_eq_of_ne h]
  · simp

lemma lawSet_nonempty [Nonempty I] : (lawSet I).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨_, lawSet_single i⟩

lemma lawSet_convex : Convex ℝ (lawSet I) := by
  intro p hp q hq a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · simp [sum_add_distrib, ← mul_sum, hp.2, hq.2, hab]

lemma lawSet_compact : IsCompact (lawSet I) := by
  have he : lawSet I =
      Set.range (fun t => t.weights : Convexity.StdSimplex ℝ I → I → ℝ) := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext p
    simp [lawSet]
  rw [he]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous

def matrixPayoff (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  ∑ i, x i * ∑ j, y j * A i j

lemma matrixPayoff_left (A : I → J → ℝ) (y : J → ℝ) :
    ConvexOn ℝ (lawSet I) (fun x => matrixPayoff A x y) := by
  refine ⟨lawSet_convex, ?_⟩
  intro x _ x' _ a b _ _ _
  apply le_of_eq
  simp [matrixPayoff, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]

lemma matrixPayoff_right (A : I → J → ℝ) (x : I → ℝ) :
    ConcaveOn ℝ (lawSet J) (fun y => matrixPayoff A x y) := by
  refine ⟨lawSet_convex, ?_⟩
  intro y _ y' _ a b _ _ _
  apply le_of_eq
  simp only [matrixPayoff, smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- B.2.25. Finite game on two simplices, with the row player minimizing. -/
theorem finite_minimax [Nonempty I] [Nonempty J] (A : I → J → ℝ) :
    ∃ p : FiniteLaw I, ∃ q : FiniteLaw J,
      ∀ i j, p.mean (fun a => A a j) ≤ q.mean (fun b => A i b) := by
  classical
  have hc (y : J → ℝ) : Continuous (fun x => matrixPayoff A x y) := by
    unfold matrixPayoff
    fun_prop
  have hd (x : I → ℝ) : Continuous (fun y => matrixPayoff A x y) := by
    unfold matrixPayoff
    fun_prop
  obtain ⟨x, hx, y, hy, h⟩ := Sion.exists_isSaddlePointOn (f := matrixPayoff A)
    lawSet_nonempty lawSet_convex lawSet_compact
    (fun y _ => (hc y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ => (matrixPayoff_left A y).quasiconvexOn)
    lawSet_convex lawSet_nonempty lawSet_compact
    (fun x _ => (hd x).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ => (matrixPayoff_right A x).quasiconcaveOn)
  refine ⟨⟨x, hx.1, hx.2⟩, ⟨y, hy.1, hy.2⟩, ?_⟩
  intro i j
  simpa [FiniteLaw.mean, matrixPayoff, Pi.single_apply, ite_mul]
    using h _ (lawSet_single i) _ (lawSet_single j)


variable {U : Type*}

/-- B.2.26. If every maximizing law admits a strict response, finitely many
responses suffice. The family U may be topologically unstructured. -/
theorem finite_responses (A : U → J → ℝ) (r : ℝ)
    (hr : ∀ q : FiniteLaw J, ∃ i, q.mean (A i) < r) :
    ∃ s : Finset U, ∀ q : FiniteLaw J, ∃ i ∈ s, q.mean (A i) < r := by
  let D (i : U) := {y : J → ℝ | ∑ j, y j * A i j < r}
  have ho (i : U) : IsOpen (D i) := isOpen_lt (by fun_prop) continuous_const
  have hcover : lawSet J ⊆ ⋃ i, D i := by
    intro y hy
    obtain ⟨i, hi⟩ := hr ⟨y, hy.1, hy.2⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨s, hs⟩ := lawSet_compact.elim_finite_subcover D ho hcover
  refine ⟨s, fun q => ?_⟩
  have hm : q.wt ∈ lawSet J := ⟨q.nonneg, q.sum_eq_one⟩
  obtain ⟨i, h⟩ := Set.mem_iUnion.mp (hs hm)
  obtain ⟨hi, hi'⟩ := Set.mem_iUnion.mp h
  exact ⟨i, hi, hi'⟩

/-- B.2.27. Approximate saddle with finite minimizing support. The value is
within ε from below against *all* minimizing actions, and the chosen finite
law is within ε from above against each pure maximizing action. -/
theorem approximate_minimax (A : U → J → ℝ) {l h ε : ℝ} (hε : 0 < ε)
    (lower : ∃ q : FiniteLaw J, ∀ i, l ≤ q.mean (A i))
    (upper : ∃ i, ∀ j, A i j ≤ h) :
    ∃ V : ℝ, l ≤ V ∧ V ≤ h ∧
      ∃ (q : FiniteLaw J) (s : Finset U) (p : FiniteLaw s),
        (∀ i, V - ε ≤ q.mean (A i)) ∧
        (∀ j, p.mean (fun i => A i.val j) ≤ V + ε) := by
  classical
  let B := {r : ℝ | ∃ q : FiniteLaw J, ∀ i, r ≤ q.mean (A i)}
  have hb : h ∈ upperBounds B := by
    obtain ⟨i, hi⟩ := upper
    rintro r ⟨q, hq⟩
    exact (hq i).trans (q.mean_le hi)
  have hl : l ∈ B := lower
  let V := sSup B
  have hlow : l ≤ V := le_csSup ⟨h, hb⟩ hl
  have hhigh : V ≤ h := csSup_le ⟨l, hl⟩ hb
  obtain ⟨r, ⟨q, hq⟩, hr⟩ := exists_lt_of_lt_csSup (s := B) ⟨l, hl⟩
    (show V - ε < sSup B from sub_lt_self V hε)
  have hresp (q' : FiniteLaw J) : ∃ i, q'.mean (A i) < V + ε := by
    by_contra! hh
    have hv : V + ε ∈ B := ⟨q', hh⟩
    have ht : V + ε ≤ V := le_csSup ⟨h, hb⟩ hv
    linarith
  obtain ⟨s, hs⟩ := finite_responses A (V + ε) hresp
  obtain ⟨i, hi, _⟩ := hs q
  have : Nonempty s := ⟨⟨i, hi⟩⟩
  have : Nonempty J := q.exists_sample
  obtain ⟨p, q', hgame⟩ := finite_minimax (fun i : s => A i.val)
  obtain ⟨a, ha, hweak⟩ := hs q'
  refine ⟨V, hlow, hhigh, q, s, p, fun i => hr.le.trans (hq i), ?_⟩
  exact fun j => (hgame ⟨a, ha⟩ j).trans hweak.le

end Cerny.Phase
