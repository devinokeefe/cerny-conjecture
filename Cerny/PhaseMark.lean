module

public import Cerny.PhaseRound

/-!
# B.4. Mismatch accounting for marks
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset

variable {k m r H L j : ℕ} {T α Q : Type*} [DecidableEq Q]

def Board.drift (B : Board m T α Q) (P : Draft k m T r) (x : Q) : ℝ :=
  |flag (x ∈ B.state P (anchor k)) - B.freq P x|

structure Marked (B : Board m T α Q) (P : Draft k m T r) (D : Finset Q)
    (H L : ℕ) : Prop where
  safe : Safe B P D H L
  drift : ∀ x ∈ D, 1/3 ≤ B.drift P x

def Board.endpoints (B : Board m T α Q) (p : Pattern m T) := B.A.act B.R (run B.C p)

def Quiet (B : Board m T α Q) (H j : ℕ) (M : ℝ) : Prop :=
  ∀ p q, Same p q → ∀ D : Finset Q, D.card ≤ j →
    B.A.Protected (B.endpoints p ∪ D) H →
    B.A.Protected (B.endpoints q ∪ D) H →
    ∑ x ∈ D, |flag (x ∈ B.endpoints p) - flag (x ∈ B.endpoints q)| ≤ M

variable {B : Board m T α Q} {P : Draft k m T r} {D : Finset Q}

lemma Board.drift_bound (B : Board m T α Q) (P : Draft k m T r) (x : Q) :
    B.drift P x ≤ (fair k).mean fun b =>
      |flag (x ∈ B.state P (anchor k)) - flag (x ∈ B.state P b)| := by
  have h := (fair k).abs_mean_le (fun b =>
    flag (x ∈ B.state P (anchor k)) - flag (x ∈ B.state P b))
  rw [FiniteLaw.mean_sub, FiniteLaw.mean_const] at h
  exact h

/-- B.4.35. No deterministic run of j marks can fit the comparison
budget when the total budget is below j/3. -/
theorem Marked.limit {M : ℝ} (hm : Marked B P D H L) (hq : Quiet B H j M)
    (hj : D.card ≤ j) :
    (D.card : ℝ) / 3 ≤ M := by
  have hp (b : Bits k) : B.A.Protected (B.state P b ∪ D) H :=
    (hm.safe b).mono (Nat.le_add_right _ _)
  calc
    _ = ∑ _ ∈ D, (1/3 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ D, B.drift P x := sum_le_sum hm.drift
    _ ≤ ∑ x ∈ D, (fair k).mean (fun b =>
        |flag (x ∈ B.state P (anchor k)) - flag (x ∈ B.state P b)|) :=
      sum_le_sum fun x _ => B.drift_bound P x
    _ ≤ _ := by
      rw [← FiniteLaw.mean_sum]
      exact (fair k).mean_le fun b => hq _ _ (P.same (anchor k) b) D hj (hp _) (hp _)

variable [Fintype Q]

lemma Safe.drift_transport (hs : Safe B P D H L) (hr : Rules B H L j)
    (h : r < m) (d : T) (a : Bool) (x : Q) (hx : x ∈ D) :
    B.drift (P.extend h d (fun _ => a)) (B.A.evalFrom x (B.C ⟨r,h⟩ d a)) =
      B.drift P x := by
  have he (b : Bits k) : B.A.evalFrom x (B.C ⟨r,h⟩ d a) ∈
      B.state (P.extend h d (fun _ => a)) b ↔ x ∈ B.state P b := by
    rw [B.state_extend]
    exact mem_iff_act (hs.protected h b) (hr.len _ _ _)
      subset_union_left (mem_union_right _ hx)
  simp only [Board.drift, Board.freq, he]

omit [Fintype Q] in
lemma Board.drift_new (B : Board m T α Q) (P : Draft k m T r)
    (h : r < m) (d : T) (a : Bool) :
    B.drift (P.extend h d (fun _ => a)) B.p =
      |flag (B.test P h d a (anchor k)) - B.beta P h d a| := by
  simp only [Board.drift, Board.freq, Board.beta, Board.test, Board.state_extend]
  rfl

/-- A fresh deterministic command preserves all discrepancies and adds a
new discrepancy. Mark cardinality increases by exactly one. -/
theorem Marked.extend (hm : Marked B P D H L) (hr : Rules B H L j)
    (h : r < m) (d : T) (a : Bool) (ha : B.p ∉ B.A.act D (B.C ⟨r,h⟩ d a))
    (hd : 1/3 ≤ |flag (B.test P h d a (anchor k)) - B.beta P h d a|) :
    ∃ D' : Finset Q, D'.card = D.card + 1 ∧
      Marked B (P.extend h d (fun _ => a)) D' H L := by
  refine ⟨insert B.p (B.A.act D (B.C ⟨r,h⟩ d a)), ?_, hm.safe.extend hr h d a, ?_⟩
  · rw [card_insert_of_notMem ha, (B.A.card_act_eq_iff _ _).mpr
      (hm.safe.marks h _ (hr.len _ _ _))]
  · intro y hy
    rcases mem_insert.mp hy with he | hy
    · rw [he, B.drift_new]
      exact hd
    · obtain ⟨x, hx, rfl⟩ := B.A.mem_act.mp hy
      rw [hm.safe.drift_transport hr h d a x hx]
      exact hm.drift x hx

end Cerny.Phase.Game
