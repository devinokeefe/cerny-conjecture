module

public import Cerny.PhaseSuite

/-!
# B.4. Turning the group test into a common comparison

A mark may be absent from both endpoints. Adjoining every mark to each
endpoint guarantees the protection required by the test in either case.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset

private lemma compare_two {a b x y e : ℝ} (h : |x - y| ≤ e) :
    |a - b| ≤ |a + x - 1| + |b + y - 1| + e := by
  rw [show a - b = ((a + x - 1) - (b + y - 1)) - (x - y) by ring]
  have ha (r s : ℝ) : |r - s| ≤ |r| + |s| := by
    simpa using abs_sub_le r 0 s
  exact (ha _ _).trans (add_le_add (ha _ _) h)

variable {T α Q : Type*} [Fintype Q] [DecidableEq Q] {A : DFA α Q}
    {F : Finset (Q → Q)} {G : Trial A T F}
    {m H L j W Z : ℕ} {w d : List α} {D M δ : ℝ}

namespace Frame

variable (U : Frame G w d m H L j W Z) (Y : GroupTest A G.R d H j W D M)

def group (x : BoundedSets Q j × Q) : Probe G m D where
  r := m
  bound := le_rfl
  u := d
  J := fun _ _ => Y.J x.1 x.2
  secure := U.secure_d
  suffix := fun _ _ _ _ _ => rfl
  energy := fun _ _ => Y.energy _ _

/-- B.4.41. Arithmetic of Test II. The aggregate loss is at most
2M + 2jmδ even for marks absent from the anchor. -/
theorem quiet (s : Fin m → F) (hδ : 0 ≤ δ)
    (hs : ∀ x, (U.group Y x).Steady δ s) :
    Quiet (G.board s) H j (2 * M + j * (m * (2 * δ))) := by
  intro p q hpq S hS hp hq
  let X : BoundedSets Q j := ⟨S,hS⟩
  let b (v : Pattern m T) (x : Q) := flag (x ∈ (G.board s).endpoints v)
  let e (v : Pattern m T) (x : Q) := (U.group Y (X,x)).value s v
  have h₁ : ∑ x ∈ S, |b p x + e p x - 1| ≤ M :=
    Y.control X _ (U.history s p).property hp
  have h₂ : ∑ x ∈ S, |b q x + e q x - 1| ≤ M :=
    Y.control X _ (U.history s q).property hq
  have h₃ (x : Q) : |e p x - e q x| ≤ m * (2 * δ) :=
    hs (X,x) p q hpq fun l hl => (l.isLt.not_ge hl).elim
  refine (sum_le_sum (s := S) fun x _ =>
    compare_two (a := b p x) (b := b q x) (h₃ x)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, two_mul M]
  exact add_le_add (add_le_add h₁ h₂)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity))

end Frame

end Cerny.Phase.Game
