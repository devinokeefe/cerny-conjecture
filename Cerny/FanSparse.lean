module

public import Cerny.FanRoutes
public import Cerny.PhaseMinimax

/-!
# Case B, §6.2. One common sparse-pair law

The word sample is indexed by the finite set of transformations. Its
distribution is chosen before the pair and bounded relation are supplied.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {α σ Ω Λ : Type*} [Fintype Ω] [Fintype Λ]

/-- Simultaneous avoidance of every fixed bounded relation on distinct
outputs. There is no claim of a common exceptional event. -/
def SparseLaw (A : DFA α σ) (d : FiniteLaw Ω) (W : Ω → List α) (D : ℕ) (ε : ℝ) : Prop :=
  ∀ x y (S : σ → Finset σ), (∀ a, (S a).card ≤ D) →
    d.prob (fun i => A.evalFrom x (W i) ≠ A.evalFrom y (W i) ∧
      A.evalFrom y (W i) ∈ S (A.evalFrom x (W i))) ≤ ε

variable {A : DFA α σ} {D : ℕ} {ε : ℝ}

theorem SparseLaw.prepend {d : FiniteLaw Ω} {W : Ω → List α}
    (h : SparseLaw A d W D ε) (p : FiniteLaw Λ) (V : Λ → List α) :
    SparseLaw A (p.prod d) (fun ij => V ij.1 ++ W ij.2) D ε := by
  intro x y S hs
  simp only [FiniteLaw.prob, FiniteLaw.mean_prod, DFA.evalFrom_of_append]
  exact p.mean_le (fun i => h _ _ S hs)

variable [Fintype σ] [DecidableEq σ] {s J L T K : ℕ} {Z : Finset (σ → σ)}

/-- B6.2.10. Reverse counting and finite minimax give a law on a
single representative for each transformation. -/
theorem PairRoutes.sparse_law (P : PairRoutes A s L J K)
    (hread : ∀ w : List α, w.length ≤ J * L → transition A w ∈ Z)
    (hrep : ∀ z ∈ Z, ∃ w : List α, w.length ≤ T ∧ transition A w = z)
    (hε : 0 ≤ ε)
    (hgap : Z.card * ((K * D : ℕ) : ℝ)^J < (ε * s)^J) :
    ∃ (d : FiniteLaw (↥Z)) (W : ↥Z → List α),
      (∀ i, (W i).length ≤ T) ∧ SparseLaw A d W D ε := by
  classical
  choose W hW he using fun z : ↥Z => hrep z.val z.property
  have heval (z : ↥Z) (x : σ) : A.evalFrom x (W z) = z.val x := congrFun (he z) x
  have : Nonempty (PairTest σ D) :=
    ⟨⟨(A.start, A.start, fun _ => ∅), fun _ => Nat.zero_le _⟩⟩
  have : Nonempty (↥Z) := ⟨⟨_, hread [] (Nat.zero_le _)⟩⟩
  let payoff := fun (z : ↥Z) (t : PairTest σ D) => flag (pairBad A t (W z))
  obtain ⟨d, p, hgame⟩ := Phase.finite_minimax payoff
  obtain ⟨w, hw, hsmall⟩ :=
    (P.branch D).response p (P.reverse D) hread hε hgap
  let z : ↥Z := ⟨_, hread w hw⟩
  have hzw (x : σ) : A.evalFrom x (W z) = A.evalFrom x w := heval z x
  have heq : payoff z = fun t => flag ((P.branch D).bad t w) := by
    funext t
    simp only [payoff, PairRoutes.branch, pairBad, hzw]
  refine ⟨d, W, hW, ?_⟩
  intro x y S hS
  have ht := hgame z ⟨(x, y, S), hS⟩
  rw [heq] at ht
  exact ht.trans hsmall.le

/-- B6.2.11. The common sparse-pair theorem in finite scale parameters. -/
theorem sparse_law_of_fans {F : ℕ} {R : Finset σ}
    (hc : A.StronglyConnected) (hR : Fintype.card σ ≤ R.card * K)
    (hfan : ∀ x y, x ≠ y → A.FanAt x y R s F)
    (hL : F + Fintype.card σ ≤ L)
    (hp : A.Protected R (Fintype.card σ + J * L))
    (hT : J * L ≤ T)
    (hZ : ∀ z, z ∈ Z ↔ ∃ w : List α, w.length ≤ T ∧ transition A w = z)
    (hε : 0 ≤ ε)
    (hgap : Z.card * ((K * D : ℕ) : ℝ)^J < (ε * s)^J) :
    ∃ (d : FiniteLaw (↥Z)) (W : ↥Z → List α),
      (∀ i, (W i).length ≤ T) ∧ SparseLaw A d W D ε := by
  obtain ⟨P⟩ := exists_pair_routes hc hR hfan hL hp
  exact P.sparse_law (fun w hw => (hZ _).mpr ⟨_, hw.trans hT, rfl⟩)
    (fun z => (hZ z).mp) hε hgap

end Cerny
