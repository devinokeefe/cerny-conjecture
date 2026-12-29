module

public import Cerny.PhaseKnown
public import Cerny.PhaseGroup

/-!
# B.4. Finite obstruction with the exact Part 2 record and Part 3 tests
-/

@[expose] public section

namespace Cerny.Phase.Game

open Sampling Real

variable {T α : Type*} {Q : Type} [Fintype Q] [DecidableEq Q] [Fintype T]
    {A : DFA α Q} {F : Finset (Q → Q)} [Nonempty F] {G : Trial A T F}
    {m k H L j W Z : ℕ} {w d : List α} {D E B δ K U M R V : ℝ} {price : ℕ → ℝ}

/-- B.4.44. The public suite is indexed by all small sets and labels.
A fixed datum has only m suffix probes. The distribution of histories
is chosen before the datum and after testing the public suite. -/
theorem Frame.contradiction (X : Frame G w d m H L j W Z)
    (h : Stable K F) (hK : 0 ≤ K) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hgap : 4 * K * D * (1 + U) < δ ^ 2)
    (hc₁ : MenuBudget (Fin m) m T U)
    (hc₂ : MenuBudget (BoundedSets Q j × Q) m T U)
    (hR : 200 ≤ R) (hj : 1 ≤ (j : ℝ)) (hj' : (j : ℝ) ≤ R)
    (hk : R ^ 40 ≤ (k : ℝ)) (hlog : log (Fintype.card Q + 1 : ℝ) ≤ R ^ 2)
    (hV : V ≤ R ^ 34) (hM : 2 * M + j * (m * (2 * δ)) < (j : ℝ) / 3)
    (hm : k * j ≤ m) (hsmall : m * (2 * δ) < 1)
    (hz : 2 * B ≤ Z)
    (hprior : PriorEstimate (record A w W price E B) V)
    (single : ∀ g : Datum A (Origins A w) price E B, Nonempty (PrivateTest d H D g))
    (group : Nonempty (GroupTest A G.R d H j W D M)) : False := by
  classical
  let Y (g : Datum A (Origins A w) price E B) := Classical.choice (single g)
  obtain ⟨Y'⟩ := group
  have hlen (g : Datum A (Origins A w) price E B) : g.z.length ≤ Z := by
    exact_mod_cast (g.length_z.trans_le hz).le
  exact obstruction G A.card_pos h hK hD hδ hgap hc₁ hc₂ hR hj hj' hk hlog hV
    hM hm X.rules X.history hprior (fun g => X.single (Y g) (hlen g)) (X.group Y')
    (fun g s => X.knows (Y g) (hlen g) s hsmall) (fun s => X.quiet Y' s hδ)

end Cerny.Phase.Game
