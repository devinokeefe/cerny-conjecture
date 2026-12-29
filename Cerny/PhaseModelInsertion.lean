module

public import Cerny.PhaseModelStage
public import Cerny.PhaseModelGain

/-!
# Ordered count to simultaneous two-sided insertion

The law pairs at adjacent length splits need not be coupled. Combine
the left marginal at the first split with the right marginal at the
second. Their hidden-coin competitors are legal at the opposite splits.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Finset
open scoped Classical

universe u

variable {n H s : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a v w h : List ι} {L R : Draw ι} {ε δ : ℝ}


open FiniteLaw

private lemma crossing (v : ℕ → ℝ) {D : ℝ}
    (hv : ∀ i, i ≤ s → |v i| ≤ D) (hd : 64*D < ε^2*s) :
    ∃ i, i < s ∧ v i - v (i+1) < ε^2/32 := by
  by_contra! h
  have hu (k : ℕ) (hk : k ≤ s) : ε^2/32*k ≤ v 0 - v k := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      linarith only [ih (by omega), h k hk]
  linarith only [hu s le_rfl, hd, (abs_le.mp (hv 0 (Nat.zero_le _))).2,
    (abs_le.mp (hv s le_rfl)).1]

private def enlarge (X : Draw ι) (f : List ι → List ι) : Draw ι where
  Ω := Bool × X.Ω
  finite := inferInstance
  law := fairCoin.prod X.law
  word t := if t.1 then f (X.word t.2) else X.word t.2

private def hidden (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (L R : Draw ι) (h : List ι) (b : Bool) :=
  run A Y a L R (if b then h else [])

private lemma shift_gain (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (a : List ι) (L R : Draw ι) (h : List ι) :
    gain (hidden A Y a L R h) L.law R.law =
      payoff A Y a L (enlarge R (fun w => h ++ w)) -
      payoff A Y a (enlarge L (fun w => w ++ h)) R := by
  have hr : (fun (i : L.Ω) (t : Bool × R.Ω) => hidden A Y a L R h t.1 i t.2) =
      run A Y a L (enlarge R (fun w => h ++ w)) [] := by
    funext i t
    rcases t with ⟨b,j⟩
    cases b <;> simp [hidden, run, enlarge, List.append_assoc]
  have hl : (fun (t : Bool × L.Ω) (j : R.Ω) => hidden A Y a L R h t.1 t.2 j) =
      run A Y a (enlarge L (fun w => w ++ h)) R [] := by
    funext t j
    rcases t with ⟨b,i⟩
    cases b <;> simp [hidden, run, enlarge, List.append_assoc]
  unfold gain
  rw [hr,hl]
  rfl

private lemma split {b c d v z : ℕ} (x : Stage A Y a b z)
    (y : Stage A Y a v c) (hx : d+c ≤ z) (hy : b+d ≤ v)
    (hd : payoff A Y a x.left x.right - payoff A Y a y.left y.right < ε^2/32)
    (h : List ι) (hh : h.length ≤ d) :
    gain (hidden A Y a x.left y.right h) x.left.law y.right.law < ε^2/32 := by
  rw [shift_gain]
  refine lt_of_le_of_lt (sub_le_sub (x.maxR _ ?_) (y.minL _ ?_)) hd
  · rintro ⟨b,j⟩
    have hlen := y.lenR j
    cases b <;> simp [enlarge] <;> omega
  · rintro ⟨b,i⟩
    have hlen := x.lenL i
    cases b <;> simp [enlarge] <;> omega

theorem insertion : HasInsertion.{u} := by
  intro n ι A Y a s ε hε hd
  let V (i : ℕ) : Stage A Y a (2*n*i) (2*n*s - 2*n*i) :=
    Classical.choice (stage A Y a _ _)
  let f := fun i => payoff A Y a (V i).left (V i).right
  have hv (i : ℕ) (hi : i ≤ s) :
      |f i| ≤ Real.log (count A Y a (2*n*s)) :=
    (V i).bound (by have := Nat.mul_le_mul_left (2*n) hi; omega)
  obtain ⟨i,hi,hs⟩ := crossing f hv hd
  have hnext := Nat.mul_le_mul_left (2*n) (show i+1 ≤ s from hi)
  rw [Nat.mul_succ] at hnext
  let x := V i
  let y := V (i+1)
  have hu : 2*n+(2*n*s - 2*n*(i+1)) ≤ 2*n*s - 2*n*i := by
    rw [Nat.mul_succ]
    omega
  have hv' : 2*n*i + 2*n ≤ 2*n*(i+1) := (Nat.mul_succ (2*n) i).ge
  refine ⟨x.left,y.right,?_,?_⟩
  · intro t j
    have hx := x.lenL t
    have hy := y.lenR j
    omega
  have hboth (h : List ι) (hh : h.length ≤ 2*n) :=
    gain_bound (hidden A Y a x.left y.right h) x.left.law y.right.law hε
      (split x y hu hv' hs h hh)
  exact ⟨fun h hh => (hboth h hh).1,fun h hh => (hboth h hh).2⟩

end Cerny.Model
