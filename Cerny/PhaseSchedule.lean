module

public import Cerny.PhaseMark

/-!
# B.4. Existence of an advantageous schedule

The induction fixes the whole design from the menu and the list of
sampled alternatives. No record data enter this construction.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset

variable {k m r H L j t : ℕ} {T α Q : Type*} [DecidableEq Q]
    {B : Board m T α Q} {P : Draft k m T r} {D : Finset Q} {M τ : ℝ}

section Construction

variable [Fintype Q]

/-- B.4.36. Every phase terminates in a successful random branch before
its j slots are exhausted. The simultaneous test is used only in the
zero-fuel case. -/
theorem next_cut (hr : Rules B H L j) (hq : Quiet B H j M)
    (hM : M < (j : ℝ) / 3) (hτ : τ = 1 / (12 * j)) (ht : t < k)
    (u : ℕ) (hu : D.card + u = j) (hv : r + u ≤ m)
    (hb : Built B P τ t) (hm : Marked B P D H L) :
    ∃ r' ≤ r + u, ∃ P' : Draft k m T r', Built B P' τ (t + 1) := by
  induction u generalizing r D with
  | zero =>
    rw [Nat.add_zero] at hu
    have h := hm.limit hq hu.le
    rw [hu] at h
    exact (hM.not_ge h).elim
  | succ u ih =>
    have h : r < m := by omega
    obtain ⟨d, hd⟩ := hm.safe.branch hr h (by omega) hτ
    rcases hd with hgap | ⟨a, ha, ha'⟩
    · exact ⟨r+1, by omega, _, hb.random h ht d hgap⟩
    · obtain ⟨D', hcard, hm'⟩ := hm.extend hr h d a ha ha'
      obtain ⟨r', hle, P', hb'⟩ := ih (r := r+1) (D := D') (by omega) (by omega)
        (hb.deterministic h d a) hm'
      exact ⟨r', by omega, P', hb'⟩

theorem build (hr : Rules B H L j) (hq : Quiet B H j M)
    (hM : M < (j : ℝ) / 3) (hτ : τ = 1 / (12 * j)) (hm : k * j ≤ m)
    (t : ℕ) (ht : t ≤ k) :
    ∃ r ≤ t * j, ∃ P : Draft k m T r, Built B P τ t := by
  induction t with
  | zero => exact ⟨0, Nat.zero_le _, _, built_empty B k τ⟩
  | succ t ih =>
    obtain ⟨r, hv, P, hb⟩ := ih (by omega)
    have hl : (t + 1) * j ≤ m := (Nat.mul_le_mul_right _ ht).trans hm
    rw [Nat.succ_mul] at hl
    have hd : Marked B P ∅ H L :=
      ⟨hr.safe_empty P (by omega), by simp⟩
    obtain ⟨r', hle, P', hb'⟩ := next_cut hr hq hM hτ ht j (D := ∅) (by simp)
      (by omega) hb hd
    exact ⟨r', by rw [Nat.succ_mul]; omega, P', hb'⟩

end Construction

variable {Z : Type*}

/-- Equal readings and known later choices determine every active cut. -/
def Knows (B : Board m T α Q) (encode : Pattern m T → Z) : Prop :=
  ∀ p q, Same p q → encode p = encode q →
    ∀ i : Fin m, p i ≠ none → (∀ l, i < l → p l = q l) →
      (B.p ∈ B.A.act B.R (block B.C p 0 (i.val+1)) ↔
        B.p ∈ B.A.act B.R (block B.C q 0 (i.val+1)))

theorem Built.finish (Z : Type*) (hb : Built B P τ k) :
    ∃ cuts : Cuts k, Advantage cuts τ ∧
      ∀ encode : Pattern m T → Z, Knows B encode →
        Decodes (fun b => encode (P.plays b)) cuts := by
  choose s hs using fun i : Fin k => hb.cert i i.isLt
  refine ⟨fun i => B.cut P (s i), fun i => (hs i).2.2.2, ?_⟩
  intro encode he i b c hbc hagree
  have hx := he _ _ (P.same b c) hbc (s i) ((hs i).2.1 b)
    ((hs i).2.2.1 b c hagree)
  dsimp only [Board.cut]
  simp only [hx]

/-- B.4.37. Select a schedule and k cuts from the public comparison
alone. The same schedule works for each record map that has the
per-slot reading property. -/
theorem schedule [Fintype Q] (Z : Type*) (hr : Rules B H L j) (hq : Quiet B H j M)
    (hM : M < (j : ℝ) / 3) (hm : k * j ≤ m) :
    ∃ (plays : Bits k → Pattern m T) (cuts : Cuts k),
      Advantage cuts (1 / (12 * j)) ∧
      ∀ encode : Pattern m T → Z, Knows B encode →
        Decodes (fun b => encode (plays b)) cuts := by
  obtain ⟨_, _, P, hb⟩ := build hr hq hM rfl hm k le_rfl
  exact ⟨P.plays, hb.finish Z⟩

end Cerny.Phase.Game
