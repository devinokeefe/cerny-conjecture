module

public import Cerny.PhaseStatMinimum
public import Cerny.PhaseStatGame

/-!
# S2. Inclusion of comparison mixtures

For every real test on physical words, a legal draw has a deterministic
list of no greater mean test value at the same budget. This property
suffices for the expected rank bounds and is closed under independent
concatenation.
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat.Program

variable {ι σ : Type*} [DecidableEq σ] {A : DFA ι σ} {R : Finset σ}
    {M : Program A R} {a b : ℕ} {X Y : Draw ι}

def Legal (M : Program A R) (a : ℕ) (X : Draw ι) : Prop :=
  X.Returns A R ∧ ∀ f : List ι → ℝ, ∃ S, M.Allows S ∧ charge M.b S ≤ a ∧
    (run M.G S).mean f ≤ X.mean f

theorem legal_run {S : List (List ι)} (hs : M.Allows S) (ha : charge M.b S ≤ a) :
    M.Legal a (run M.G S) :=
  ⟨M.run_returns hs, fun _ => ⟨S, hs, ha, le_rfl⟩⟩

theorem Legal.mono (hx : M.Legal a X) (hab : a ≤ b) : M.Legal b X := by
  refine ⟨hx.1, fun f => ?_⟩
  obtain ⟨S, hs, hc, hm⟩ := hx.2 f
  exact ⟨S, hs, hc.trans hab, hm⟩

/-- S2.15. The minimizing lists for a test on concatenations may be
chosen successively, without sharing any draws. -/
theorem Legal.append (hx : M.Legal a X) (hy : M.Legal b Y) :
    M.Legal (a + b) (X.append Y) := by
  refine ⟨hx.1.append hy.1, fun f => ?_⟩
  obtain ⟨S, hs, ha, h₁⟩ := hx.2 (fun v => Y.mean (fun w => f (v ++ w)))
  obtain ⟨T, ht, hb, h₂⟩ := hy.2 (fun w => (run M.G S).mean (fun v => f (v ++ w)))
  refine ⟨S ++ T, hs.append ht, (charge_append _ _ _).trans_le (Nat.add_le_add ha hb), ?_⟩
  rw [mean_run_append, Draw.mean_append]
  rw [Draw.mean_comm (run M.G S) (run M.G T) (fun v w => f (v ++ w))]
  exact h₂.trans ((Y.mean_comm (run M.G S) (fun w v => f (v ++ w))).trans_le h₁)

variable [Finite ι]

theorem Legal.bound (hx : M.Legal a X) : M.minimum a ≤ X.imageRank A R := by
  obtain ⟨S, hs, ha, hm⟩ := hx.2 (fun v => (A.act R v).card)
  exact (M.minimum_le hs ha).trans hm

/-- S2.16. The minimum of the statistical game is attained by a
deterministic list of commands with fresh independent mixers. -/
def game (M : Program A R) : Game A R where
  nonempty := M.nonempty
  legal := M.Legal
  returns h := h.1
  mono h h' := h'.mono h
  append h h' := h.append h'
  r := M.minimum
  bound h := h.bound
  attained a := ⟨run M.G (M.best a), legal_run (M.best_allows a) (M.best_cost a), rfl⟩

end Cerny.Stat.Program
