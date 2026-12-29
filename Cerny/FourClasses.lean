module

public import Cerny.FourBits
public import Cerny.FourDeath

/-!
# Simultaneous counts (40). The name classes of an activation

Only the source rows whose pushes remain outside the small subspace
are used. The preimages are recorded for the projected rank, while
the names describe the output rows.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Diffuse
open scoped Classical

variable {n B H d t s T : ℕ} {ι : Type*} {R : Type*} [Field R]
    {A : DFA ι (Fin n)} {a J D v w : List ι} {Y : Finset (Fin n)}
    {x : Fin n}

/-- Origins belonging to nonsingleton fibres. -/
def multi (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (w : List ι) : Finset (Fin n) :=
  Y.filter fun x => 2 ≤ (cell A Y w (A.evalFrom x w)).card

def source (A : DFA ι (Fin n)) (W U : Submodule R (Fin n → R))
    (s : ℕ) (w : List ι) : Set (Fin n → R) :=
  {b | Primitive W U s b ∧ Primitive W U s (push R A w b)}

def classRows (A : DFA ι (Fin n)) (a : List ι) (W U : Submodule R (Fin n → R))
    (s : ℕ) (w : List ι) (T : ℕ) (c : Names n) : Set (Fin n → R) :=
  {b | b ∈ source A W U s w ∧ name A a U T (push R A w b) = c}

variable {U W : Submodule ℚ (Fin n → ℚ)} {b c : Fin n → ℚ}

theorem source_nonzero (hb : b ∈ source A W U s w) (hx : b x ≠ 0) :
    push ℚ A w b (A.evalFrom x w) ≠ 0 :=
  (hb.1.at_image hb.2 hx).trans_ne hx

theorem live_double (hw : W ≤ null ℚ A Y D) (z : Cancels A Y D H)
    (hl : w.length ≤ 2*H) (hb : b ∈ source A W U s w)
    (hx : x ∈ multi A Y w) (hxb : b x ≠ 0) :
    (cell A Y w (A.evalFrom x w)).card = 2 := by
  have hlt : ¬ 3 ≤ (cell A Y w (A.evalFrom x w)).card :=
    fun hh => source_nonzero hb hxb (z.rat (hw hb.1.mem) hl hh)
  have := (mem_filter.mp hx).2
  omega

theorem same_name (u : Detector A Y a W U J B d t)
    (q : Generated W U s) (hw : W ≤ null ℚ A Y D) (z : Cancels A Y D H)
    (hroom : w.length + T + n + a.length + J.length ≤ 2*H)
    (hx : x ∈ multi A Y w) (hb : b ∈ source A W U s w) (hc : c ∈ source A W U s w)
    (hxb : b x ≠ 0) (hxc : c x ≠ 0) :
    name A a U T (push ℚ A w b) = name A a U T (push ℚ A w c) :=
  double_name u q z hroom (live_double hw z (by omega) hb hx hxb)
    (hw hb.1.mem) (hw hc.1.mem) hb.2 (source_nonzero hb hxb)
    hc.2 (source_nonzero hc hxc)

theorem unique_class (u : Detector A Y a W U J B d t)
    (q : Generated W U s) (hw : W ≤ null ℚ A Y D) (z : Cancels A Y D H)
    (hroom : w.length + T + n + a.length + J.length ≤ 2*H)
    (hx : x ∈ multi A Y w) {i j : Names n}
    (hi : x ∈ carrier (Submodule.span ℚ (classRows A a W U s w T i)))
    (hj : x ∈ carrier (Submodule.span ℚ (classRows A a W U s w T j))) :
    i = j := by
  obtain ⟨b,⟨hb,rfl⟩,hxb⟩ := carrier_span.mp hi
  obtain ⟨c,⟨hc,rfl⟩,hxc⟩ := carrier_span.mp hj
  exact same_name u q hw z hroom hx hb hc hxb hxc

end Cerny.Four
