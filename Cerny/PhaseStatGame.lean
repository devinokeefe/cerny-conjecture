module

public import Cerny.PhaseDraw

/-!
# S2. Admissible draws and minimum expected ranks

Admissibility is monotone in cost and stable under independent
concatenation. An attaining draw is required at each integer cost.
These hypotheses will be verified using mixtures of deterministic
command lists.
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat

variable {ι σ : Type*} [DecidableEq σ]

structure Game (A : DFA ι σ) (R : Finset σ) where
  nonempty : R.Nonempty
  legal : ℕ → Draw ι → Prop
  returns : ∀ {a X}, legal a X → X.Returns A R
  mono : ∀ {a b X}, a ≤ b → legal a X → legal b X
  append : ∀ {a b X Y}, legal a X → legal b Y → legal (a + b) (X.append Y)
  r : ℕ → ℝ
  bound : ∀ {a X}, legal a X → r a ≤ X.imageRank A R
  attained : ∀ a, ∃ X, legal a X ∧ X.imageRank A R = r a

namespace Game

variable {A : DFA ι σ} {R : Finset σ} (G : Game A R)

/-- One common draw gives simultaneous domination for all outputs. -/
def Comparison [Fintype σ] (L₀ : ℕ) : Prop :=
  ∀ a b : FiniteLaw σ, ∃ X : Draw ι, G.legal L₀ X ∧
    ∀ y, (1/2:ℝ) * (A.wordLaw X.law X.word b).wt y ≤
      (A.wordLaw X.law X.word a).wt y

theorem ge_one (a : ℕ) : 1 ≤ G.r a := by
  obtain ⟨X, _, hx⟩ := G.attained a
  exact (X.imageRank_ge A G.nonempty).trans_eq hx

theorem pos (a : ℕ) : 0 < G.r a := zero_lt_one.trans_le (G.ge_one a)

theorem le_card (a : ℕ) : G.r a ≤ R.card := by
  obtain ⟨X, hx, _⟩ := G.attained a
  exact (G.bound hx).trans (X.imageRank_le A R)

theorem antitone : Antitone G.r := by
  intro a b hab
  obtain ⟨X, hx, he⟩ := G.attained a
  exact (G.bound (G.mono hab hx)).trans_eq he

theorem comp_bound {a h : ℕ} {X : Draw ι} (hx : G.legal a X) (ha : a ≤ h) :
    G.r h ≤ X.imageRank A R := G.bound (G.mono ha hx)

end Game

end Cerny.Stat
