module

public import Cerny.FanRaise
public import Mathlib.Data.Finset.Prod

/-!
# Case B, Part 5.4. Anchored compression

The commands for one set are chosen successively, on images after
the already constructed prefix. Every surviving pair remains
separated after all subsequent commands.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} {A : DFA α σ} {H B T d : ℕ}

/-- B5.4.1. Process every pair of a prescribed finite list. -/
theorem Raising.process (h : Raising A B T) (E : Finset (σ × σ))
    (hl : H + E.card * B ≤ T) :
    ∃ v : List α, v.length ≤ E.card * B ∧ ∀ e ∈ E,
      A.evalFrom e.1 v = A.evalFrom e.2 v ∨
      Far A (A.evalFrom e.1 v) (A.evalFrom e.2 v) H := by
  classical
  induction E using Finset.induction_on generalizing H with
  | empty => exact ⟨[], Nat.zero_le _, by simp⟩
  | @insert e S he ih =>
    rw [Finset.card_insert_of_notMem he, Nat.succ_mul] at hl ⊢
    obtain ⟨u, hu, hs⟩ := ih (H := H + B) (by omega)
    obtain ⟨v, hv, ha⟩ := h (A.evalFrom e.1 u) (A.evalFrom e.2 u)
    refine ⟨u ++ v, by rw [List.length_append]; omega, ?_⟩
    intro p hp
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ha.imp_right fun hfar => hfar.mono (by omega)
    rcases hs _ hp' with hh | hh
    · exact .inl (congrArg (fun x => A.evalFrom x v) hh)
    · exact .inr (hh.append (by omega))

variable [DecidableEq σ]

/-- B5.4.2. Compress to a protected packet with an explicitly reserved
horizon. The initial labels need not themselves be protected. -/
theorem Raising.compress (h : Raising A B T)
    {S : Finset σ} (hs : S.card ≤ d) (hl : H + d ^ 2 * B ≤ T) :
    ∃ v : List α, v.length ≤ d ^ 2 * B ∧ A.Protected (A.act S v) H := by
  have hcost : (S ×ˢ S).card * B ≤ d ^ 2 * B := by
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs)
  obtain ⟨v, hv, he⟩ := h.process (S ×ˢ S)
    ((Nat.add_le_add_left hcost H).trans hl)
  refine ⟨v, hv.trans hcost, ?_⟩
  intro w hw x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := A.mem_act.mp hx
  obtain ⟨q, hq, rfl⟩ := A.mem_act.mp hy
  exact (he (p,q) (Finset.mem_product.mpr ⟨hp, hq⟩)).resolve_right
    (fun hfar => hfar w hw hxy)

end Cerny.Fan
