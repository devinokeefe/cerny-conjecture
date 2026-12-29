module

public import Cerny.PhaseProbe

/-!
# B.4. Conditional obstruction for a sampled board

All finite parameters are explicit. Test II is a single suite of fixed
probes. Test I may use a different suite for each possible datum. The
chosen schedule and histories depend only on the sampled board and
the outcome of Test II.
-/

@[expose] public section

namespace Cerny.Phase.Game

open Sampling Real

variable {n m k H L j : ℕ} {T α S Γ : Type*} {Q : Type}
    [DecidableEq Q] [Fintype Q] [Fintype T]
    {A : DFA α Q} {F : Finset (Q → Q)} [Nonempty F]
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]

def MenuBudget (W : Type*) [Fintype W] (m : ℕ) (T : Type*) [Fintype T] (U : ℝ) :=
  (Fintype.card (W × Fin m × Pattern m T × T) : ℝ) * (4 * exp (-U)) ≤ 1/4

/-- B.4.40. One public success test, then one conditioned decoding test. -/
theorem obstruction (G : Trial A T F) {K U D δ R M V : ℝ}
    (hn : 0 < n) (h : Stable K F)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hgap : 4 * K * D * (1 + U) < δ ^ 2)
    (hc₁ : MenuBudget W₁ m T U) (hc₂ : MenuBudget W₂ m T U)
    (hR : 200 ≤ R) (hj : 1 ≤ (j : ℝ)) (hj' : (j : ℝ) ≤ R)
    (hk : R ^ 40 ≤ (k : ℝ)) (hlog : log (n + 1 : ℝ) ≤ R ^ 2)
    (hV : V ≤ R ^ 34) (hM : M < (j : ℝ) / 3) (hm : k * j ≤ m)
    (hr : ∀ s : Fin m → F, Rules (G.board s) H L j)
    (history : (Fin m → F) → Pattern m T → S)
    {test : Γ → S → Record n} (hprior : PriorEstimate test V)
    (E₁ : Γ → W₁ → Probe G m D) (E₂ : W₂ → Probe G m D)
    (h₁ : ∀ g s, (∀ w, (E₁ g w).Steady δ s) →
      Knows (G.board s) (fun p => test g (history s p)))
    (h₂ : ∀ s, (∀ w, (E₂ w).Steady δ s) → Quiet (G.board s) H j M) :
    False := by
  apply conditioned_obstruction hn hprior hR hj hj' hk hlog hV
    (fun s => ∀ w, (E₂ w).Steady δ s)
    (fun g s => ∀ w, (E₁ g w).Steady δ s)
    (probes E₂ h hK hD hδ hgap hc₂)
    (fun g => probes (E₁ g) h hK hD hδ hgap hc₁)
  intro s hs
  obtain ⟨plays, cuts, ha, he⟩ := schedule (Record n) (hr s) (h₂ s hs) hM hm
  exact ⟨fun b => history s (plays b), cuts, ha, fun g hg => he _ (h₁ g s hg)⟩

end Cerny.Phase.Game
