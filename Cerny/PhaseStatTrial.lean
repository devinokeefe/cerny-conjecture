module

public import Cerny.PhaseStatHits
public import Cerny.PhaseStatImages

/-!
# S2. Independent samples in the rank product

The two sides are (U,A) and (B,V), with U,V from a longer budget
and A,B from a shorter one. Between them the common comparison draw
is independent of both sides. D can depend only on (B,V).
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat.Trial

variable {ι σ : Type*} [DecidableEq σ]

abbrev Left (X Z : Draw ι) := Z.Ω × X.Ω
abbrev Right (X Z : Draw ι) := X.Ω × Z.Ω
abbrev Sample (X Z G : Draw ι) := Left X Z × G.Ω × Right X Z

def law (X Z G : Draw ι) : FiniteLaw (Sample X Z G) :=
  (Z.law.prod X.law).prod (G.law.prod (X.law.prod Z.law))

def old (A : DFA ι σ) (R : Finset σ) (X Z : Draw ι) (i : Left X Z) : Finset σ :=
  A.act R (Z.word i.1)

def missing (A : DFA ι σ) (R : Finset σ) (X Z : Draw ι) (i : Left X Z) : Finset σ :=
  A.act R (X.word i.2) \ A.act (old A R X Z i) (X.word i.2)

def through (A : DFA ι σ) (X Z G : Draw ι)
    (Y : Left X Z → Finset σ) (D : Right X Z → Finset σ) (s : Sample X Z G) : ℝ :=
  (A.hits (Y s.1) (G.word s.2.1 ++ X.word s.2.2.1) (D s.2.2)).card

theorem rotate {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (a : FiniteLaw I) (g : FiniteLaw J) (b : FiniteLaw K)
    (f : I → J → K → ℝ) :
    (a.prod (g.prod b)).mean (fun s => f s.1 s.2.1 s.2.2) =
      b.mean (fun k => a.mean fun i => g.mean fun j => f i j k) := by
  rw [FiniteLaw.mean_prod, ← a.mean_comm b (fun i k => g.mean fun j => f i j k)]
  congr 1
  funext i
  rw [FiniteLaw.mean_prod]
  exact g.mean_comm b _

theorem through_mean (A : DFA ι σ) (X Z G : Draw ι)
    (Y : Left X Z → Finset σ) (D : Right X Z → Finset σ) :
    (law X Z G).mean (through A X Z G Y D) =
      (X.law.prod Z.law).mean (fun k =>
        hits A (Z.law.prod X.law) Y G (X.word k.1) (D k)) :=
  rotate (Z.law.prod X.law) G.law (X.law.prod Z.law)
    (fun i j k => (A.hits (Y i) (G.word j ++ X.word k.1) (D k)).card)

theorem mass_old (A : DFA ι σ) (R : Finset σ) (X Z : Draw ι) :
    mass (Z.law.prod X.law) (old A R X Z) = Z.imageRank A R := by
  simp only [mass, old, FiniteLaw.mean_prod, FiniteLaw.mean_const, Draw.imageRank, Draw.mean]

theorem mass_missing (A : DFA ι σ) (R : Finset σ) (X Z : Draw ι) (hr : Z.Returns A R) :
    mass (Z.law.prod X.law) (missing A R X Z) + (Z.append X).imageRank A R =
      X.imageRank A R := by
  change mass _ _ + (Z.law.prod X.law).mean (fun i =>
    ((A.act R (Z.word i.1 ++ X.word i.2)).card : ℝ)) = _
  rw [mass, ← FiniteLaw.mean_add]
  calc
    _ = (Z.law.prod X.law).mean (fun i => ((A.act R (X.word i.2)).card : ℝ)) := by
      congr 1
      funext i
      rw [DFA.act_append]
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (A.act_mono (hr i.1) (X.word i.2))
    _ = _ := by
      rw [FiniteLaw.mean_prod]
      exact Z.law.mean_const (X.imageRank A R)

variable [Fintype σ] {A : DFA ι σ} {R : Finset σ}

/-- S2.5. The draw G is independent of the last two samples.
One G works for all choices of their random target set. -/
theorem compare {M : Game A R} {L₀ : ℕ} (hc : M.Comparison L₀) (X Z : Draw ι) :
    ∃ G : Draw ι, M.legal L₀ G ∧ ∀ D : Right X Z → Finset σ,
      Z.imageRank A R * (law X Z G).mean (through A X Z G (missing A R X Z) D) ≤
        2 * mass (Z.law.prod X.law) (missing A R X Z) *
          (law X Z G).mean (through A X Z G (old A R X Z) D) := by
  obtain ⟨G, hg, h⟩ := Game.compare_sets hc (Z.law.prod X.law)
    (old A R X Z) (missing A R X Z)
  refine ⟨G, hg, fun D => ?_⟩
  rw [through_mean, through_mean, ← mass_old A R X Z, ← FiniteLaw.mul_mean,
    ← FiniteLaw.mul_mean]
  exact (X.law.prod Z.law).mean_mono (fun k => h (X.word k.1) (D k))

end Cerny.Stat.Trial
