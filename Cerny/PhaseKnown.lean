module

public import Cerny.PhaseRead

/-!
# B.4. The suffix decoder
-/

@[expose] public section

namespace Cerny.Phase.Game

open Finset

lemma equal_bits {P R : Prop} {x y : ℝ}
    (h : flag P + x = flag R + y) (hd : |x - y| < 1) :
    P ↔ R := by
  constructor
  · intro hp
    by_contra hr
    rw [flag_of_true hp, flag_of_false hr] at h
    linarith [(abs_lt.mp hd).1]
  · intro hr
    by_contra hp
    rw [flag_of_true hr, flag_of_false hp] at h
    linarith [(abs_lt.mp hd).2]

lemma Same.active {m : ℕ} {T : Type*} {p q : Pattern m T}
    (hs : Same p q) (i : Fin m) (hi : p i ≠ none) : q i ≠ none := by
  intro h
  have he := hs i
  rw [h] at he
  exact hi (by simpa using he)

namespace Frame

variable {T α Q : Type*} [Fintype Q] [DecidableEq Q] {A : DFA α Q}
    {F : Finset (Q → Q)} {G : Trial A T F}
    {m H L j W Z : ℕ} {w d : List α} {D E B δ : ℝ} {price : ℕ → ℝ}

/-- B.4.43. Equal records and equal later choices imply equal cut bits.
Both readings use the same private column because the suffix agrees. -/
theorem knows (U : Frame G w d m H L j W Z) {g : Datum A (Origins A w) price E B}
    (Y : PrivateTest d H D g) (hz : g.z.length ≤ Z) (s : Fin m → F)
    (hδ : m * (2 * δ) < 1)
    (hs : ∀ i, (U.single Y hz i).Steady δ s) :
    Knows (G.board s) (fun p => record A w W price E B g (U.history s p)) := by
  intro p q hpq hr i hi he
  have htail : tail G s p i g.z = tail G s q i g.z := by
    unfold tail
    rw [block_agree (C := G.commands s) (p := p) (q := q) (a := i.val+1)
      (b := m) (fun l hl _ => he l hl)]
  obtain ⟨f, hf, hf'⟩ := Y.witness _ _ (U.tail_priv s p i hz)
  have hid := g.determines_after (X := visit A w (U.history s p))
    (Y := visit A w (U.history s q)) hr d hf
  have hp := U.read Y hz s p i hi f hf'
  have hq := U.read Y hz s q i (hpq.active i hi) f (by rw [← htail]; exact hf')
  rw [hp, hq] at hid
  exact equal_bits hid ((hs i p q hpq (fun l hl => he l hl)).trans_lt hδ)

end Frame

end Cerny.Phase.Game
