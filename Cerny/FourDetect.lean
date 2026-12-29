module

public import Cerny.FourOrbit
public import Cerny.FourKill

/-!
# Separation (27). Distinguish every surviving row with a fixed suffix

The preimage condition for all prefixes defines a stable subspace.
A single near-injective prefix bounds its carrier. The orbit lemma
then shortens each test on the original, physical alphabet.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module Rowan Stat
open scoped Classical

variable {n B d t : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {a J : List ι} {Y : Finset (Fin n)}
    {G : Draw ι} {ρ q : ℝ} {U W : Submodule R (Fin n → R)}

/-- All returns followed by J send these rows into U. -/
def silent (A : DFA ι (Fin n)) (a J : List ι) (W U : Submodule R (Fin n → R)) :
    Submodule R (Fin n → R) where
  carrier := {b | b ∈ W ∧ ∀ v, push R A (v++a++J) b ∈ U}
  zero_mem' := ⟨W.zero_mem,fun v => by rw [map_zero]; exact U.zero_mem⟩
  add_mem' := by
    rintro b c ⟨hb,hb'⟩ ⟨hc,hc'⟩
    exact ⟨W.add_mem hb hc,fun v => by rw [map_add]; exact U.add_mem (hb' v) (hc' v)⟩
  smul_mem' := by
    rintro d b ⟨hb,hb'⟩
    exact ⟨W.smul_mem d hb,fun v => by rw [map_smul]; exact U.smul_mem _ (hb' v)⟩

theorem silent_stable (h : Stable A a W) (J : List ι) (U : Submodule R (Fin n → R)) :
    Stable A a (silent A a J W U) := by
  rintro v b ⟨hb,ht⟩
  refine ⟨h v b hb,fun w => ?_⟩
  simpa only [push_append] using ht (v++a++w)

theorem detect (u : Maximal A Y a W U d) (hw : carrier W ⊆ Y)
    (hs : Stable A a W) (hv : ∃ v, Y.card - (A.act Y (v++a++J)).card ≤ t)
    (hr : 2*(8*d + 2*t) ≤ Y.card)
    (b : Fin n → R) (hb : b ∈ W) (hu : b ∉ U) :
    ∃ v : List ι, v.length < n ∧ push R A (v++a++J) b ∉ U := by
  let V := silent A a J W U
  have hl : V ≤ W := fun _ h => h.1
  have hh : carrier V ⊆ Y := (carrier_mono hl).trans hw
  have hsmall : 2*(carrier V).card ≤ Y.card := by
    obtain ⟨v,hv⟩ := hv
    have hm : V.map (push R A (v++a++J)) ≤ U := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx.2 v
    have h₁ := missing_map (A:=A) hh (v++a++J)
    have h₂ := (card_le_card (carrier_mono hm)).trans u.size
    have h₃ := card_le_card hh
    omega
  have hle : V ≤ U := u.greatest V hl (silent_stable hs J U) hsmall
  by_contra! hno
  apply hu
  apply hle
  refine ⟨hb,fun v => ?_⟩
  have hshort : ∀ v : List ι, v.length < n →
      push R A v b ∈ U.comap (push R A (a++J)) := by
    intro w h
    change push R A (a++J) (push R A w b) ∈ U
    rw [← push_append,← List.append_assoc]
    exact hno w h
  rw [List.append_assoc,push_append]
  exact orbit_test A b hshort v

structure Detector (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (W U : Submodule R (Fin n → R)) (J : List ι) (B d t : ℕ) : Prop where
  maximal : Maximal A Y a W U d
  base : carrier W ⊆ Y
  stable : Stable A a W
  short : Short A Y (t*B) (t*d) J
  ends : ∃ v, J = v++a
  kill : ∀ b ∈ U, push R A J b = 0
  test : ∀ b ∈ W, b ∉ U → ∃ v : List ι, v.length < n ∧ push R A (v++a++J) b ∉ U

theorem exists_detector (g : Route A Y G B d ρ)
    (hg : ∀ i, ∃ v, G.word i = v++a)
    (hw : carrier W ⊆ Y) (hs : Stable A a W)
    (hq : ρ + (10*d)/Y.card ≤ q) (hq' : q ≤ 1/4)
    (ht : 0 < t) (hsmall : n*q^t < 1)
    (hr : 32*d + 4*(t*d) ≤ Y.card) :
    ∃ U J, Detector A Y a W U J B d t := by
  have h : ρ + 2*d/Y.card ≤ 1/4 := by
    apply le_trans _ (hq.trans hq')
    gcongr
    norm_num
  obtain ⟨U,u⟩ := exists_maximal g hg h hw (by omega)
  obtain ⟨J,hJ,he,hkill⟩ := erase g hg u hq ht hsmall
  refine ⟨U,J,u,hw,hs,hJ,he,hkill,?_⟩
  apply detect (t:=d+t*d) u hw hs _ (by omega)
  obtain ⟨i⟩ := G.law.exists_sample
  obtain ⟨v,hv⟩ := hg i
  refine ⟨v,?_⟩
  rw [← hv,DFA.act_append]
  have h₁ := (A.loss_subset (g.returns i) J).trans hJ.2.2
  have h₂ := g.loss i
  omega

end Cerny.Four
