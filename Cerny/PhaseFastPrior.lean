module

public import Cerny.PhaseFastMenu
public import Cerny.PhaseFastSpread

/-!
# Fast pair mixing, 6. Fresh test priors and a common law

Only the two marginal laws of the endpoints are used. No conditioning
on the terminal transformation occurs in this estimate.
-/

@[expose] public section
noncomputable section

namespace Cerny.FastPair

open Finset

variable {σ ι Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA ι σ} {R : Finset σ} {q K s D L J T : ℕ} {d : FiniteLaw Ω}
    {W : Ω → List ι} {ρ ε : ℝ}

def shifted (A : DFA ι σ) (t : PairTest σ D) (u : List ι) : PairTest σ D :=
  ⟨(A.evalFrom t.val.1 u, A.evalFrom t.val.2.1 u, t.val.2.2), t.property⟩

def prior (A : DFA ι σ) (p : FiniteLaw (PairTest σ D)) (d : FiniteLaw Ω)
    (W : Ω → List ι) : FiniteLaw (PairTest σ D) :=
  (p.prod d).transport (fun i => shifted A i.1 (W i.2))

/-- The same parameters work for every short map and every suffix.
Only a rank bound, rather than exact protection, is used at this scale. -/
structure Margin (A : DFA ι σ) (R : Finset σ) (d : FiniteLaw Ω)
    (W : Ω → List ι) (ρ : ℝ) (q K s J L T : ℕ) : Prop where
  root : R.Nonempty
  code : Fintype.card σ ≤ R.card * K
  mix : Mixer A d W ρ
  error : (R.card : ℝ) * ρ ≤ 1
  loss : ∀ v : List ι, v.length ≤ T → R.card - (A.act R v).card ≤ q
  cost : ∀ i, (W i).length + J * L ≤ T
  fan : s ≤ q
  positive : 1 ≤ q
  room : q^3 ≤ Fintype.card σ

namespace Margin

variable (h : Margin A R d W ρ q K s J L T)

include h

theorem shifted_fee (t : PairTest σ D) (w v : List ι) (hw : w.length ≤ J * L)
    (hv : v.length ≤ J * L) :
    d.mean (fun i => (fee A R s K v (transition A w) (shifted A t (W i)) : ℝ)) ≤
      6 * K^2 * (D : ℝ) := by
  have hw' (i : Ω) : R.card - (A.act R (W i ++ w)).card ≤ q := by
    apply h.loss
    rw [List.length_append]
    exact (Nat.add_le_add_left hw _).trans (h.cost _)
  have hv' := h.loss v (hv.trans ((Nat.le_add_left _ _).trans
    (h.cost (Classical.choice d.exists_sample))))
  have h₁ := first_bounds A R v h.fan h.positive h.room hv'
  have h₂ := second_bounds A v h.fan h.positive
  have hf := spread h.mix h.root h.code h.error h.room h.positive w hw' t.val.1 _
    h₁.1 h₁.2
  have hg := spread h.mix h.root h.code h.error h.room h.positive w hw' t.val.2.1 _
    h₂.1 h₂.2
  simp only [fee, shifted, transition, Nat.cast_mul, Nat.cast_add, d.mul_mean, d.mean_add]
  simp only [DFA.evalFrom_of_append] at hf hg
  exact (mul_le_mul_of_nonneg_left (add_le_add hf hg) (by positivity)).trans_eq (by ring)

/-- FP6.1. The menu estimate for a fresh test, with z and the
suffix fixed before forming the test average. -/
theorem reverse (P : PairRoutes A s L 0 K) (hr : ∀ a, P.code a ∈ R)
    (p : FiniteLaw (PairTest σ D)) {Z : Finset (σ → σ)}
    (hrep : ∀ z ∈ Z, ∃ w : List ι, w.length ≤ J * L ∧ transition A w = z) :
    (P.branch D).MeanReverse (prior A p d W) (transition A) J
      (6 * (K : ℝ)^2 * D) Z := by
  intro z hz v hv
  obtain ⟨w, hw, rfl⟩ := hrep _ hz
  refine ⟨fun t => ↑(fee A R s K v (transition A w) t), ?_, fun t =>
    reverse_step P hr t _ v⟩
  rw [prior, FiniteLaw.mean_transport, FiniteLaw.mean_prod]
  exact p.mean_le fun t => h.shifted_fee t w v hw hv

/-- FP6.2. One common averaged suffix after the one-point mixer works
against every pair and every bounded relation. -/
theorem law (P : PairRoutes A s L 0 K) (hr : ∀ a, P.code a ∈ R)
    {Z : Finset (σ → σ)}
    (hread : ∀ w : List ι, w.length ≤ J * L → transition A w ∈ Z)
    (hrep : ∀ z ∈ Z, ∃ w : List ι, w.length ≤ J * L ∧ transition A w = z)
    (hε : 0 ≤ ε) (hgap : Z.card * (6 * (K : ℝ)^2 * D)^J < (ε * s)^J) :
    ∃ (e : FiniteLaw ↥Z) (V : ↥Z → List ι), (∀ i, (V i).length ≤ J * L) ∧
      SparseLaw A (e.prod d) (fun i => W i.2 ++ V i.1) D ε := by
  classical
  choose V hV he using fun z : ↥Z => hrep z.val z.property
  have heval (z : ↥Z) (x : σ) : A.evalFrom x (V z) = z.val x := congrFun (he z) x
  have : Nonempty (PairTest σ D) :=
    ⟨⟨(A.start, A.start, fun _ => ∅), fun _ => Nat.zero_le _⟩⟩
  have : Nonempty (↥Z) := ⟨⟨_, hread [] (Nat.zero_le _)⟩⟩
  let payoff := fun (z : ↥Z) (t : PairTest σ D) =>
    d.mean (fun i => flag (pairBad A t (W i ++ V z)))
  obtain ⟨e, p, hgame⟩ := Phase.finite_minimax payoff
  obtain ⟨w, hw, hsmall⟩ := (P.branch D).mean_response _ (h.reverse P hr p hrep)
    (by positivity) hread hε hgap
  let z : ↥Z := ⟨_, hread w hw⟩
  have hzw (x : σ) : A.evalFrom x (V z) = A.evalFrom x w := heval z x
  have heq : p.mean (payoff z) = (prior A p d W).prob (fun t => (P.branch D).bad t w) := by
    rw [FiniteLaw.prob, prior, FiniteLaw.mean_transport, FiniteLaw.mean_prod]
    simp only [payoff, PairRoutes.branch, shifted, pairBad, DFA.evalFrom_of_append, hzw]
  refine ⟨e, V, hV, ?_⟩
  intro x y S hS
  have ht := hgame z ⟨(x, y, S), hS⟩
  rw [heq] at ht
  rw [FiniteLaw.prob, FiniteLaw.mean_prod]
  exact ht.trans hsmall.le

end Margin

end Cerny.FastPair
