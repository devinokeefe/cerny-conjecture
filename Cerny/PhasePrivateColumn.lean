module

public import Cerny.PhaseListBudget
public import Cerny.PhaseSuite

/-!
# B.3.5. Test I

A target is first routed into R, outside the origins of the bad terminal
cells. The disjoint-list construction then gives a single averaged
column in the recorded invariant space. This proof uses no minimax
over the list of rivals.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Lists

open Finset Game

variable {α Q : Type*} [DecidableEq Q] [Fintype Q] {A : DFA α Q}
    {H j : ℕ} {d w : List α} {price : ℕ → ℝ} {E B : ℝ}

def badRoots (g : Datum A (Origins A w) price E B) :=
  A.hits (A.fullImage w) g.terminal (A.fullImage g.terminal \ g.good)

lemma badRoots_card (g : Datum A (Origins A w) price E B)
    (hloss : (A.rank w : ℝ) - (A.act (A.fullImage w) g.terminal).card ≤ A.rank w / 8) :
    4 * (badRoots g).card ≤ (A.fullImage w).card := by
  have hs := A.card_hits_add_card_act_le (A.fullImage w)
    (A.fullImage g.terminal \ g.good) g.terminal []
  rw [List.append_nil, A.act_nil] at hs
  have hf := g.few
  rw [origins_card] at hf
  have h : 8 * A.rank w ≤ A.rank w + 8 * (A.act (A.fullImage w) g.terminal).card := by
    exact_mod_cast (show 8 * (A.rank w : ℝ) ≤ A.rank w +
      8 * ((A.act (A.fullImage w) g.terminal).card : ℝ) by linarith)
  unfold DFA.rank at hf h
  unfold badRoots
  omega

lemma good_cell (g : Datum A (Origins A w) price E B) (x : Q)
    (hx : x ∈ A.fullImage w) (hbad : x ∉ badRoots g) :
    A.evalFrom x g.terminal ∈ g.good := by
  by_contra hn
  apply hbad
  apply A.mem_hits.mpr
  exact ⟨hx, mem_sdiff.mpr ⟨A.mem_act.mpr ⟨x,mem_univ _,rfl⟩,hn⟩⟩

namespace Budget

variable (U : Budget A (A.fullImage w) d H j)
    (g : Datum A (Origins A w) price E B)

theorem private_column (hc : U.Cap g.terminal)
    (hs : ∀ y, (A.hits (A.fullImage w) g.terminal {y}).card ≤ U.B)
    (hloss : (A.rank w : ℝ) - (A.act (A.fullImage w) g.terminal).card ≤ A.rank w / 8)
    (S : Finset Q) (x : Q) :
    ∃ J : Q → ℝ, (∑ y, J y ^ 2 ≤ U.energy) ∧
      (A.Private S x H → ∃ f ∈ g.toTests.space,
        ∀ y ∈ A.act S d, f y = flag (y = A.evalFrom x d) + J y) := by
  by_cases hp : A.Private S x H
  · let z := A.evalFrom x d
    let Y := A.act S d
    have hz : A.Private Y z (3 * U.J) := hp.transport U.safe
    obtain ⟨X⟩ := U.individual hc (A.act_subset_fullImage S d) hz hs
      (badRoots g) (badRoots_card g hloss)
    let c (i : Fin U.M) := A.evalFrom (A.evalFrom z (X.G i)) g.terminal
    let col (i : Fin U.M) := A.pullColumn (X.G i) (outputColumn A g.terminal (c i))
    have hcol (i : Fin U.M) : col i ∈ g.toTests.space :=
      g.spans _ (good_cell g _ (X.valid i).1 (X.valid i).2) _
    let f := (U.M : ℝ)⁻¹ • ∑ i, col i
    have hf : f ∈ g.toTests.space := g.toTests.space.smul_mem _
      (g.toTests.space.sum_mem (fun i _ => hcol i))
    refine ⟨X.noise U.draws z, X.energy U.draws (U.restrict hc
      (A.act_subset_fullImage _ _)) (mem_singleton_self _), fun _ => ⟨f,hf,?_⟩⟩
    intro y hy
    apply Eq.trans _ (X.split U.draws z hy)
    rw [FiniteLaw.prob, mean_of_average]
    simp only [f, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, col, DFA.pullColumn_apply,
      outputColumn, c, DFA.evalFrom_of_append]
  · exact ⟨fun _ => 0, by simp [energy]; positivity, fun h => (hp h).elim⟩

/-- B.3.5.4. A simultaneous choice of columns, valid independently of
every public sample. -/
theorem private_test (hc : U.Cap g.terminal)
    (hs : ∀ y, (A.hits (A.fullImage w) g.terminal {y}).card ≤ U.B)
    (hloss : (A.rank w : ℝ) - (A.act (A.fullImage w) g.terminal).card ≤ A.rank w / 8) :
    Nonempty (PrivateTest d H U.energy g) := by
  choose J hJ hf using U.private_column g hc hs hloss
  exact ⟨⟨J,hJ,hf⟩⟩

end Budget

end Cerny.Phase.Lists
