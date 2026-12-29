module

public import Cerny.PhaseDraft
public import Cerny.SelectorPrivate

/-!
# B.4. Marks in a deterministic run

The invariant is ordinary protection of each current history after adjoining
all marks, including marks absent from that history. The invariant suffices
even when two different histories fail joint protection.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset

variable {k m r H L j : ℕ} {T α Q : Type*} [DecidableEq Q]

def reserve (m r H L : ℕ) := H + (m - r) * L

lemma reserve_step (h : r < m) : L + reserve m (r + 1) H L = reserve m r H L := by
  unfold reserve
  rw [show m - r = (m - (r + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

lemma reserve_le (m r H L : ℕ) : reserve m r H L ≤ H + m * L :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _

lemma reserve_ge (h : r < m) : L ≤ reserve m r H L :=
  le_trans (Nat.le_add_right _ _) (reserve_step h).le

/-- Budget L per command and reserve H after all commands. -/
structure Rules [Fintype Q] (B : Board m T α Q) (H L j : ℕ) : Prop where
  start : B.A.Protected B.R (H + m * L)
  enough : j < B.R.card
  len : ∀ i d a, (B.C i d a).length ≤ L
  priv : ∀ i d a, B.A.Private (insert B.p (B.A.fullImage (B.C i d a))) B.p (H + m * L)
  menu : ∀ i (U : Finset Q), U.Nonempty → B.A.Protected U L → ∃ d,
    ¬ (B.p ∈ B.A.act U (B.C i d false) ↔ B.p ∈ B.A.act U (B.C i d true))

def Safe (B : Board m T α Q) (P : Draft k m T r) (D : Finset Q) (H L : ℕ) : Prop :=
  ∀ b, B.A.Protected (B.state P b ∪ D) (reserve m r H L)

variable {B : Board m T α Q} {P : Draft k m T r} {D : Finset Q}

lemma Safe.protected (hs : Safe B P D H L) (h : r < m) (b : Bits k) :
    B.A.Protected (B.state P b ∪ D) L := (hs b).mono (reserve_ge h)

lemma Safe.marks (hs : Safe B P D H L) (h : r < m) :
    B.A.Protected D L :=
  (hs.protected h (fun _ => false)).restrict subset_union_right

lemma mem_iff_act {A : DFA α Q} {S U : Finset Q} {x : Q} {v : List α}
    (hp : A.Protected U L) (hv : v.length ≤ L) (hs : S ⊆ U) (hx : x ∈ U) :
    A.evalFrom x v ∈ A.act S v ↔ x ∈ S := by
  constructor
  · intro hh
    obtain ⟨y, hy, he⟩ := A.mem_act.mp hh
    exact (hp v hv (hs hy) hx he) ▸ hy
  · intro hh
    exact A.mem_act.mpr ⟨_,hh,rfl⟩

variable [Fintype Q]

lemma Rules.cost (hr : Rules B H L j) (P : Draft k m T r) (h : r ≤ m) (b : Bits k) :
    (run B.C (P.plays b)).length + reserve m r H L ≤ H + m * L := by
  rw [run, block_split _ _ (Nat.zero_le r) h,
    block_blank (fun i hi _ => P.blank b i hi), List.append_nil]
  have he : r * L + (m - r) * L = m * L := by rw [← Nat.add_mul, Nat.add_sub_of_le h]
  have hlen := block_length (P.plays b) 0 r hr.len
  rw [Nat.sub_zero] at hlen
  unfold reserve
  omega

lemma Rules.safe_empty (hr : Rules B H L j) (P : Draft k m T r) (h : r ≤ m) :
    Safe B P ∅ H L := by
  intro b
  rw [union_empty]
  exact hr.start.transport (hr.cost P h b)

lemma Rules.many (hr : Rules B H L j) (P : Draft k m T r) (b : Bits k) :
    j < (B.state P b).card := by
  unfold Board.state
  rw [(B.A.card_act_eq_iff _ _).mpr (hr.start _ (by
    have := run_length (P.plays b) hr.len
    omega))]
  exact hr.enough

lemma Safe.extend (hs : Safe B P D H L) (hr : Rules B H L j)
    (h : r < m) (d : T) (a : Bool) :
    Safe B (P.extend h d (fun _ => a)) (insert B.p (B.A.act D (B.C ⟨r,h⟩ d a))) H L := by
  intro b
  let v := B.C ⟨r,h⟩ d a
  have hv : v.length + reserve m (r + 1) H L ≤ reserve m r H L :=
    (Nat.add_le_add_right (hr.len ⟨r,h⟩ d a) _).trans_eq (reserve_step h)
  have ht := (hs b).transport hv
  have hi : B.A.act (B.state P b ∪ D) v ⊆ insert B.p (B.A.fullImage v) :=
    (B.A.act_subset_fullImage _ _).trans (subset_insert _ _)
  have hp := ht.insert_private hi ((hr.priv _ _ _).mono (reserve_le _ _ _ _))
  rw [B.state_extend]
  simp only [DFA.act, image_union, union_insert] at hp ⊢
  exact hp

end Cerny.Phase.Game
