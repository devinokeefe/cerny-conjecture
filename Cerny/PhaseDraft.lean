module

public import Cerny.PhaseBlock
public import Cerny.PhaseFair

/-!
# B.4. Schedules with certified binary cuts

All branch choices are deterministic functions of the k input bits.
Completed cuts retain a common command suffix whenever the later bits agree.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

structure Board (m : ℕ) (T α Q : Type*) where
  A : DFA α Q
  C : Commands m T α
  R : Finset Q
  p : Q

variable {k m r t : ℕ} {T α Q : Type*}

structure Draft (k m : ℕ) (T : Type*) (r : ℕ) where
  plays : Bits k → Pattern m T
  same : ∀ b c, Same (plays b) (plays c)
  blank : ∀ b (i : Fin m), r ≤ i.val → plays b i = none

def Draft.empty (k m : ℕ) (T : Type*) : Draft k m T 0 where
  plays := fun _ _ => none
  same := fun _ _ _ => rfl
  blank := fun _ _ _ => rfl

def Draft.extend (P : Draft k m T r) (h : r < m) (d : T)
    (y : Bits k → Bool) : Draft k m T (r + 1) where
  plays := fun b => put (P.plays b) ⟨r,h⟩ d (y b)
  same := fun b c => (P.same b c).replace _ _ _ _
  blank := fun b i hi =>
    (put_other (P.plays b) ⟨r,h⟩ d (y b) (show i ≠ ⟨r,h⟩ from
      ne_of_gt (show (⟨r,h⟩ : Fin m) < i from hi))).trans (P.blank b i (by omega))

variable [DecidableEq Q]

def Board.state (B : Board m T α Q) (P : Draft k m T r) (b : Bits k) : Finset Q :=
  B.A.act B.R (run B.C (P.plays b))

def Board.cut (B : Board m T α Q) (P : Draft k m T r) (i : Fin m) (b : Bits k) : Bool :=
  decide (B.p ∈ B.A.act B.R (block B.C (P.plays b) 0 (i.val + 1)))

lemma Board.state_extend (B : Board m T α Q) (P : Draft k m T r) (h : r < m)
    (d : T) (y : Bits k → Bool) (b : Bits k) :
    B.state (P.extend h d y) b = B.A.act (B.state P b) (B.C ⟨r,h⟩ d (y b)) := by
  unfold state
  dsimp only [Draft.extend]
  rw [run_extend d _ (P.blank b), DFA.act_append]

lemma Board.cut_new (B : Board m T α Q) (P : Draft k m T r) (h : r < m)
    (d : T) (y : Bits k → Bool) (b : Bits k) :
    B.cut (P.extend h d y) ⟨r,h⟩ b = true ↔
    B.p ∈ B.A.act (B.state P b) (B.C ⟨r,h⟩ d (y b)) := by
  rw [← B.state_extend P h d y b, state, run, block_split _ _ (Nat.zero_le (r+1)) h,
    block_blank (fun i hi _ => (P.extend h d y).blank b i hi), List.append_nil]
  exact decide_eq_true_iff

lemma Board.cut_old (B : Board m T α Q) (P : Draft k m T r) (h : r < m)
    (d : T) (y : Bits k → Bool) {i : Fin m} (hi : i.val < r) :
    B.cut (P.extend h d y) i = B.cut P i := by
  have he (b : Bits k) : block B.C ((P.extend h d y).plays b) 0 (i.val + 1) =
      block B.C (P.plays b) 0 (i.val + 1) := by
    apply block_agree
    exact fun j _ hj => put_other (P.plays b) ⟨r,h⟩ d (y b)
      (show j ≠ ⟨r,h⟩ from ne_of_lt (show j < (⟨r,h⟩ : Fin m) from (by
        change j.val < r; omega)))
  funext b
  unfold cut
  simp only [he]

/-- A slot certifying the advantage and suffix property of bit i. -/
def Certified (B : Board m T α Q) (P : Draft k m T r) (τ : ℝ) (i : Fin k) : Prop :=
  ∃ s : Fin m, s.val < r ∧ (∀ b, P.plays b s ≠ none) ∧
    (∀ b c, (∀ j, i < j → b j = c j) →
      ∀ l, s < l → P.plays b l = P.plays c l) ∧
    GoodBit i (B.cut P s) τ

/-- Through phase t the schedule uses only the bits with index below t. -/
structure Built (B : Board m T α Q) (P : Draft k m T r) (τ : ℝ) (t : ℕ) : Prop where
  early : ∀ b c, (∀ i, i.val < t → b i = c i) → P.plays b = P.plays c
  cert : ∀ i : Fin k, i.val < t → Certified B P τ i

variable {B : Board m T α Q} {P : Draft k m T r} {τ : ℝ}

lemma built_empty (B : Board m T α Q) (k : ℕ) (τ : ℝ) :
    Built B (Draft.empty k m T) τ 0 where
  early := fun _ _ _ => rfl
  cert := fun _ hi => (Nat.not_lt_zero _ hi).elim

lemma Certified.extend {i : Fin k} (hc : Certified B P τ i)
    (h : r < m) (d : T) (y : Bits k → Bool)
    (hy : ∀ b c, (∀ j, i < j → b j = c j) → y b = y c) :
    Certified B (P.extend h d y) τ i := by
  obtain ⟨s, hs, hn, he, hg⟩ := hc
  refine ⟨s, by omega, ?_, ?_, ?_⟩
  · intro b
    dsimp only [Draft.extend]
    rw [put_other _ _ _ _ (show s ≠ ⟨r,h⟩ from ne_of_lt hs)]
    exact hn b
  · intro b c hb l hl
    dsimp only [Draft.extend]
    by_cases heq : l = ⟨r,h⟩
    · subst l; rw [put_self, put_self, hy b c hb]
    rw [put_other _ _ _ _ heq, put_other _ _ _ _ heq]
    exact he b c hb l hl
  · rw [B.cut_old P h d y hs]
    exact hg

/-- B.4.29. A deterministic extension preserves all earlier certificates. -/
theorem Built.deterministic (hb : Built B P τ t) (h : r < m) (d : T) (a : Bool) :
    Built B (P.extend h d (fun _ => a)) τ t where
  early b c hc := by dsimp only [Draft.extend]; rw [hb.early b c hc]
  cert _ hi := (hb.cert _ hi).extend h d _ (fun _ _ _ => rfl)

def Board.test (B : Board m T α Q) (P : Draft k m T r)
    (h : r < m) (d : T) (a : Bool) (b : Bits k) : Prop :=
  B.p ∈ B.A.act (B.state P b) (B.C ⟨r,h⟩ d a)

def Board.beta (B : Board m T α Q) (P : Draft k m T r)
    (h : r < m) (d : T) (a : Bool) : ℝ := (fair k).prob (B.test P h d a)

/-- B.4.30. An independent binary choice with a gap creates the next cut. -/
theorem Built.random (hb : Built B P τ t) (h : r < m) (ht : t < k) (d : T)
    (hgap : τ ≤ |B.beta P h d true - B.beta P h d false|) :
    Built B (P.extend h d (fun b => b ⟨t,ht⟩)) τ (t + 1) := by
  constructor
  · intro b c hc
    dsimp only [Draft.extend]
    rw [hb.early b c (fun i hi => hc i (by omega)), hc ⟨t,ht⟩ (Nat.lt_succ_self _)]
  intro i hi
  by_cases hi' : i.val < t
  · exact (hb.cert i hi').extend h d _ (fun b c he => he ⟨t,ht⟩ hi')
  have heq : i = ⟨t,ht⟩ := Fin.ext (by simp; omega)
  subst i
  refine ⟨⟨r,h⟩, Nat.lt_succ_self _, ?_, ?_, ?_⟩
  · intro b
    simp [Draft.extend]
  · intro b c _ l hl
    exact ((P.extend h d (fun a => a ⟨t,ht⟩)).blank b l hl).trans
      ((P.extend h d (fun a => a ⟨t,ht⟩)).blank c l hl).symm
  · apply goodBit_of_gap (B.test P h d) _ (B.cut_new P h d _) hgap
    intro a b
    have he : P.plays (flipBit ⟨t,ht⟩ b) = P.plays b := by
      apply hb.early
      intro j hj
      rw [flipBit_apply, ite_eq_right (by omega)]
    unfold Board.test Board.state
    rw [he]

end Cerny.Phase.Game
