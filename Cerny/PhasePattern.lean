module

public import Cerny.PhaseSlot

/-!
# B.4. Command patterns and trajectories

A blank slot costs zero letters. Patterns with a common schedule have
the same menu choice or the same blank at each slot. The bit is the only
entry which may differ. We allow arbitrary blanks for counting purposes.
-/

@[expose] public section

namespace Cerny.Phase.Game

abbrev Commands (m : ℕ) (T α : Type*) := Fin m → T → Bool → List α
abbrev Pattern (m : ℕ) (T : Type*) := Fin m → Option (T × Bool)

variable {T α : Type*} {m : ℕ}

def Same (p q : Pattern m T) : Prop :=
  ∀ i, (p i).map Prod.fst = (q i).map Prod.fst

def put (p : Pattern m T) (i : Fin m) (d : T) (b : Bool) : Pattern m T :=
  Function.update p i (some (d,b))

@[simp] lemma put_self (p : Pattern m T) (i : Fin m) (d : T) (b : Bool) :
    put p i d b i = some (d,b) := by simp [put]

lemma put_other (p : Pattern m T) (i : Fin m) (d : T) (b : Bool)
    {j : Fin m} (h : j ≠ i) : put p i d b j = p j := by simp [put, h]

lemma Same.replace {p q : Pattern m T} (h : Same p q) (i : Fin m) (d : T) (b c : Bool) :
    Same (put p i d b) (put q i d c) := by
  intro j
  by_cases hj : j = i
  · subst j; simp
  · rw [put_other _ _ _ _ hj, put_other _ _ _ _ hj]
    exact h j

lemma same_options {a b : Option (T × Bool)} (h : a.map Prod.fst = b.map Prod.fst) :
    a = b ∨ ∃ d, (a = some (d,false) ∧ b = some (d,true)) ∨
                 (a = some (d,true) ∧ b = some (d,false)) := by
  rcases a with _ | ⟨d,y⟩ <;> rcases b with _ | ⟨e,z⟩ <;> simp at h ⊢
  subst e
  cases y <;> cases z <;> simp

lemma one_change {p q : Pattern m T} {v : Pattern m T → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (i : Fin m) (hs : Same p q) (he : ∀ l, l ≠ i → p l = q l)
    (hv : ∀ d, |v (put p i d false) - v (put p i d true)| ≤ c) :
    |v p - v q| ≤ c := by
  have h₁ (d : T) (b : Bool) (hh : p i = some (d,b)) : put p i d b = p := by
    funext l
    by_cases hl : l = i
    · subst l; exact (put_self _ _ _ _).trans hh.symm
    exact put_other _ _ _ _ hl
  have h₂ (d : T) (b : Bool) (hh : q i = some (d,b)) : put p i d b = q := by
    funext l
    by_cases hl : l = i
    · subst l; exact (put_self _ _ _ _).trans hh.symm
    exact (put_other _ _ _ _ hl).trans (he _ hl)
  rcases same_options (hs i) with heq | ⟨d, ⟨hp,hq⟩ | ⟨hp,hq⟩⟩
  · have he' : p = q := funext fun l => by
      by_cases hl : l = i
      · exact hl ▸ heq
      exact he l hl
    simpa [he'] using hc
  · simpa only [h₁ d false hp, h₂ d true hq] using hv d
  · rw [abs_sub_comm]
    simpa only [h₁ d true hp, h₂ d false hq] using hv d

/-- B.4.27. A comparison function may itself depend on the common suffix. -/
theorem telescope {v : Pattern m T → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {r : ℕ} (hr : r ≤ m)
    (hv : ∀ (i : Fin m), i.val < r → ∀ p d,
      |v (put p i d false) - v (put p i d true)| ≤ c)
    {p q : Pattern m T} (hs : Same p q)
    (he : ∀ i : Fin m, r ≤ i.val → p i = q i) :
    |v p - v q| ≤ r * c := by
  induction r generalizing q with
  | zero =>
    have : p = q := funext fun i => he i (Nat.zero_le _)
    simp [this]
  | succ r ih =>
    let i : Fin m := ⟨r,hr⟩
    let q' := Function.update q i (p i)
    have hi : q' i = p i := by simp [q']
    have hg (l : Fin m) (hl : l ≠ i) : q' l = q l := by simp [q', hl]
    have h' : Same p q' := by
      intro l
      by_cases hl : l = i
      · subst l; rw [hi]
      rw [hg l hl]
      exact hs l
    have hh (l : Fin m) (hl : r ≤ l.val) : p l = q' l := by
      by_cases heq : l = i
      · subst l; exact hi.symm
      have : l.val ≠ r := fun h => heq (Fin.ext h)
      rw [hg l heq]
      exact he l (by omega)
    have h₁ := ih (by omega) (fun l hl => hv l (by omega)) h' hh
    have h₂ := one_change hc i (p := q') (q := q) (fun l => (h' l).symm.trans (hs l))
      hg (hv i (Nat.lt_succ_self r) q')
    refine (abs_sub_le (v p) (v q') (v q)).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add h₁ h₂

end Cerny.Phase.Game
