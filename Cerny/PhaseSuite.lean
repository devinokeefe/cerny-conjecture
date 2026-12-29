module

public import Cerny.PhaseForce
public import Cerny.PhaseHistory
public import Mathlib.Data.Fintype.Powerset

/-!
# B.4. Interface with the private-column tests of Part 3

D bounds the squared norm of each noise column. W is the path budget,
Z the maximum shift, and H the privacy reserve required by either test.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset

variable {T α Q : Type*} [Fintype Q] [DecidableEq Q] {A : DFA α Q}
    {F : Finset (Q → Q)} {G : Trial A T F}
    {m H L j W Z : ℕ} {w d : List α} {D E B : ℝ} {price : ℕ → ℝ}

abbrev BoundedSets (Q : Type*) (j : ℕ) := {S : Finset Q // S.card ≤ j}

structure GroupTest (A : DFA α Q) (R : Finset Q) (d : List α)
    (H j W : ℕ) (D M : ℝ) where
  J : BoundedSets Q j → Q → Q → ℝ
  energy : ∀ S x, ∑ y, J S x y ^ 2 ≤ D
  control : ∀ S : BoundedSets Q j, ∀ v : List α, v.length ≤ W →
    A.Protected (A.act R v ∪ S.val) H →
    ∑ x ∈ S.val, |flag (x ∈ A.act R v) +
      (∑ y ∈ A.act R (v ++ d), J S x y) - 1| ≤ M

structure PrivateTest (d : List α) (H : ℕ) (D : ℝ)
    (g : Datum A (Origins A w) price E B) where
  J : Finset Q → Q → Q → ℝ
  energy : ∀ U x, ∑ y, J U x y ^ 2 ≤ D
  witness : ∀ U x, A.Private U x H → ∃ f ∈ g.toTests.space,
    ∀ y ∈ A.act U d, f y = flag (y = A.evalFrom x d) + J U x y

structure Frame (G : Trial A T F) (w d : List α) (m H L j W Z : ℕ) where
  base : G.R = A.fullImage w
  rules : ∀ s : Fin m → F, Rules (G.board s) H L j
  paths : m * L ≤ W
  suffix : d.length ≤ H
  safe : A.Protected G.R (W + Z + d.length)
  V : Finset Q
  priv : A.Private V G.p (H + m * L + Z)
  ends : ∀ s : Fin m → F, ∀ i a b, A.fullImage (G.commands s i a b) ⊆ V

namespace Frame

variable (U : Frame G w d m H L j W Z)

def history (s : Fin m → F) (p : Pattern m T) : Path α W :=
  ⟨run (G.commands s) p, (run_length p (U.rules s).len).trans U.paths⟩

include U

lemma secure {z : List α} (hz : z.length ≤ Z) : G.Secure m (z ++ d) := by
  intro s p
  apply U.safe.mono
  have h : (run (G.commands s) p).length ≤ W := (U.history s p).property
  rw [List.length_append, List.length_append]
  omega

lemma secure_d : G.Secure m d := by
  simpa using U.secure (z := []) (Nat.zero_le _)

def tail (G : Trial A T F) (s : Fin m → F) (p : Pattern m T) (i : Fin m) (z : List α) :=
  block (G.commands s) p (i.val + 1) m ++ z

lemma tail_priv (s : Fin m → F) (p : Pattern m T) (i : Fin m)
    {z : List α} (hz : z.length ≤ Z) :
    A.Private (A.act U.V (tail G s p i z)) (A.evalFrom G.p (tail G s p i z)) H := by
  apply U.priv.transport
  have h : (block (G.commands s) p (i.val + 1) m).length ≤ m * L :=
    (block_length p _ _ (U.rules s).len).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  rw [tail, List.length_append]
  omega

end Frame

end Cerny.Phase.Game
