module

public import Cerny.PhasePattern

/-!
# B.4. Physical words on a schedule

The half-open interval [a,b) contributes precisely the nonblank commands
at slots in that interval. The length budget is measured in letters.
-/

@[expose] public section

namespace Cerny.Phase.Game

variable {T α : Type*} {m : ℕ}

def entry (C : Commands m T α) (p : Pattern m T) (i : Fin m) : List α :=
  match p i with
  | none => []
  | some (d,b) => C i d b

def block (C : Commands m T α) (p : Pattern m T) (a : ℕ) : ℕ → List α
  | 0 => []
  | l + 1 => block C p a l ++
      if h : a ≤ l ∧ l < m then entry C p ⟨l,h.2⟩ else []

def run (C : Commands m T α) (p : Pattern m T) := block C p 0 m

lemma block_nil (C : Commands m T α) (p : Pattern m T) {a b : ℕ} (h : b ≤ a) :
    block C p a b = [] := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [block, ih (by omega), dite_eq_right (by omega)]
    rfl

lemma block_split (C : Commands m T α) (p : Pattern m T) {a b l : ℕ}
    (ha : a ≤ l) (hb : l ≤ b) :
    block C p a b = block C p a l ++ block C p l b := by
  induction b, hb using Nat.le_induction with
  | base => rw [block_nil C p le_rfl, List.append_nil]
  | succ b h ih =>
    rw [block, ih, block, List.append_assoc]
    by_cases hm : b < m
    · rw [dite_eq_left ⟨ha.trans h, hm⟩, dite_eq_left ⟨h, hm⟩]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]

lemma block_step (C : Commands m T α) (p : Pattern m T) {a : ℕ} (i : Fin m)
    (h : a ≤ i.val) :
    block C p a (i.val + 1) = block C p a i.val ++ entry C p i := by
  rw [block, dite_eq_left ⟨h, i.isLt⟩]

lemma block_congr {C D : Commands m T α} {p q : Pattern m T} {a b : ℕ}
    (he : ∀ i : Fin m, a ≤ i.val → i.val < b → entry C p i = entry D q i) :
    block C p a b = block D q a b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [block, block, ih (fun i ha hb => he i ha (by omega))]
    split
    · next h => rw [he _ h.1 (Nat.lt_succ_self _)]
    · rfl

lemma block_agree {C : Commands m T α} {p q : Pattern m T} {a b : ℕ}
    (he : ∀ i : Fin m, a ≤ i.val → i.val < b → p i = q i) :
    block C p a b = block C q a b := by
  apply block_congr
  intro i hi hj
  simp only [entry, he i hi hj]

lemma block_blank {C : Commands m T α} {p : Pattern m T} {a b : ℕ}
    (he : ∀ i : Fin m, a ≤ i.val → i.val < b → p i = none) :
    block C p a b = [] := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [block, ih (fun i ha hb => he i ha (by omega))]
    split
    · next h => simp [entry, he ⟨b,h.2⟩ h.1 (Nat.lt_succ_self _)]
    · rfl

lemma block_length {C : Commands m T α} (p : Pattern m T) (a b : ℕ)
    {L : ℕ} (h : ∀ i d e, (C i d e).length ≤ L) :
    (block C p a b).length ≤ (b - a) * L := by
  induction b with
  | zero => simp [block]
  | succ b ih =>
    rw [block, List.length_append]
    split
    · next h' =>
      rw [show b + 1 - a = b - a + 1 by omega, Nat.add_mul, Nat.one_mul]
      apply Nat.add_le_add ih
      unfold entry
      split
      · simp
      · exact h _ _ _
    · rw [List.length_nil, Nat.add_zero]
      exact ih.trans (Nat.mul_le_mul_right L (by omega))

lemma run_length {C : Commands m T α} (p : Pattern m T)
    {L : ℕ} (h : ∀ i d e, (C i d e).length ≤ L) :
    (run C p).length ≤ m * L := by
  simpa [run] using block_length p 0 m h

lemma run_split (C : Commands m T α) (p : Pattern m T) (i : Fin m) :
    run C p = (block C p 0 i.val ++ entry C p i) ++ block C p (i.val+1) m := by
  rw [run, block_split C p (Nat.zero_le (i.val+1)) i.isLt, block_step C p i (Nat.zero_le _)]

lemma run_put (C : Commands m T α) (p : Pattern m T) (i : Fin m) (d : T) (b : Bool) :
    run C (put p i d b) = (block C p 0 i.val ++ C i d b) ++ block C p (i.val+1) m := by
  rw [run_split C _ i]
  have h₁ : block C (put p i d b) 0 i.val = block C p 0 i.val := by
    apply block_agree
    exact fun j _ hj => put_other p i d b (by omega)
  have h₂ : block C (put p i d b) (i.val+1) m = block C p (i.val+1) m := by
    apply block_agree
    exact fun j hj _ => put_other p i d b (by omega)
  simp only [h₁, h₂, entry, put_self]

lemma run_extend {C : Commands m T α} {p : Pattern m T} {i : Fin m} (d : T) (b : Bool)
    (h : ∀ j : Fin m, i.val ≤ j.val → p j = none) :
    run C (put p i d b) = run C p ++ C i d b := by
  rw [run_put, run_split C p i, block_blank (C := C) (p := p) (a := i.val + 1)
    (b := m) (fun j hj _ => h j (by omega))]
  simp [entry, h i le_rfl]

end Cerny.Phase.Game
