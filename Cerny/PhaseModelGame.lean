module

public import Cerny.PhaseMinimax
public import Cerny.ChartEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Conditional entropy game

The minimizing player supplies the left factor. The payoff is the conditional
entropy with the left factor revealed, minus the conditional entropy with
the right factor revealed. Both marginals range over entire finite simplices.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Finset Phase
open scoped Classical

variable {I J T σ : Type*} [Fintype I] [Fintype J] [Fintype T] [Fintype σ]

def game (O : I → J → σ) (p : FiniteLaw I) (q : FiniteLaw J) : ℝ :=
  p.mean (fun i => (q.transport (O i)).entropy) -
  q.mean (fun j => (p.transport (fun i => O i j)).entropy)

lemma game_flip (O : I → J → σ) (p : FiniteLaw I) (q : FiniteLaw J) :
    game (fun j i => O i j) q p = -game O p q := by
  unfold game
  ring

lemma game_transport_left (O : I → J → σ) (p : FiniteLaw T)
    (q : FiniteLaw J) (f : T → I) :
    game O (p.transport f) q = game (fun t j => O (f t) j) p q := by
  simp only [game, FiniteLaw.mean_transport, FiniteLaw.entropy, FiniteLaw.wt_transport]

lemma game_transport_right (O : I → J → σ) (p : FiniteLaw I)
    (q : FiniteLaw T) (f : T → J) :
    game O p (q.transport f) = game (fun i t => O i (f t)) p q := by
  simp only [game, FiniteLaw.mean_transport, FiniteLaw.entropy, FiniteLaw.wt_transport]

private def raw (f : I → σ) (p : I → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (∑ i, p i * flag (f i = x))

private def value (O : I → J → σ) (p : I → ℝ) (q : J → ℝ) : ℝ :=
  (∑ i, p i * raw (O i) q) - ∑ j, q j * raw (fun i => O i j) p

private lemma raw_concave (f : I → σ) : ConcaveOn ℝ (lawSet I) (raw f) := by
  refine ⟨lawSet_convex, ?_⟩
  intro p hp q hq a b ha hb hab
  simp only [raw, smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_mul,
    mul_assoc, sum_add_distrib, ← mul_sum]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro x _
  exact Real.concaveOn_negMulLog.2
    (show 0 ≤ ∑ i, p i * flag (f i = x) from
      sum_nonneg fun i _ => mul_nonneg (hp.1 i) (flag_nonneg _))
    (show 0 ≤ ∑ i, q i * flag (f i = x) from
      sum_nonneg fun i _ => mul_nonneg (hq.1 i) (flag_nonneg _)) ha hb hab

private lemma value_convex (O : I → J → σ) {q : J → ℝ} (hq : q ∈ lawSet J) :
    ConvexOn ℝ (lawSet I) (fun p => value O p q) := by
  refine ⟨lawSet_convex, ?_⟩
  intro p hp p' hp' a b ha hb hab
  have h : a * (∑ j, q j * raw (fun i => O i j) p) +
      b * (∑ j, q j * raw (fun i => O i j) p') ≤
      ∑ j, q j * raw (fun i => O i j) (a • p + b • p') := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hj := (raw_concave (fun i => O i j)).2 hp hp' ha hb hab
    simp only [smul_eq_mul] at hj
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    exact mul_le_mul_of_nonneg_left hj (hq.1 j)
  have he : ∑ i, (a • p + b • p') i * raw (O i) q =
      a * (∑ i, p i * raw (O i) q) + b * (∑ i, p' i * raw (O i) q) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      sum_add_distrib, ← mul_sum]
  simp only [value, smul_eq_mul]
  rw [he]
  linarith only [h]

private lemma value_concave (O : I → J → σ) {p : I → ℝ} (hp : p ∈ lawSet I) :
    ConcaveOn ℝ (lawSet J) (fun q => value O p q) := by
  have h := (value_convex (fun j i => O i j) hp).neg
  change ConcaveOn ℝ (lawSet J) (fun q => -value (fun j i => O i j) q p) at h
  simpa only [value, neg_sub] using h

theorem game_saddle [Nonempty I] [Nonempty J] (O : I → J → σ) :
    ∃ p : FiniteLaw I, ∃ q : FiniteLaw J, ∀ p' q',
      game O p q' ≤ game O p' q := by
  have hc (q : J → ℝ) : Continuous (fun p => value O p q) := by
    unfold value raw
    fun_prop
  have hd (p : I → ℝ) : Continuous (fun q => value O p q) := by
    unfold value raw
    fun_prop
  obtain ⟨p,hp,q,hq,h⟩ := Sion.exists_isSaddlePointOn (f := value O)
    lawSet_nonempty lawSet_convex lawSet_compact
    (fun y _ => (hc y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun _ hy => (value_convex O hy).quasiconvexOn)
    lawSet_convex lawSet_nonempty lawSet_compact
    (fun x _ => (hd x).upperSemicontinuous.upperSemicontinuousOn _)
    (fun _ hx => (value_concave O hx).quasiconcaveOn)
  refine ⟨⟨p,hp.1,hp.2⟩,⟨q,hq.1,hq.2⟩,?_⟩
  intro p' q'
  exact h p'.wt ⟨p'.nonneg,p'.sum_eq_one⟩ q'.wt ⟨q'.nonneg,q'.sum_eq_one⟩

end Cerny.Model
