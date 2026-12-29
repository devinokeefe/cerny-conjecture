module

public import Cerny.FourSupport
public import Cerny.FourRational

/-!
# Simultaneous counts (17). Rows of small support

The support cutoff is imposed on the generators, before taking their
span. Pushing a row never increases its support.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Rowan
open scoped Classical

variable {n : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {X : Finset (Fin n)} {D w : List ι}
    {x : Fin n} {V W : Submodule R (Fin n → R)} {s t : ℕ}

theorem rational_carrier (A : DFA ι (Fin n)) (X : Finset (Fin n)) (D : List ι) :
    carrier (null ℚ A X D) = possible X (Null A D) := by
  ext x
  constructor
  · intro h
    obtain ⟨b,hb,hx⟩ := mem_carrier.mp h
    have hr := map_rat hb
    exact mem_possible.mpr ⟨carrier_null _ _ _ _ h,_,hr.1,hr.2,by exact_mod_cast hx⟩
  · intro h
    obtain ⟨_,b,hb,hb',hx⟩ := mem_possible.mp h
    obtain ⟨q,hq,hx',_⟩ := rational_at (A:=A) (X:=X) (D:=D) (b:=b) ⟨hb,hb'⟩ hx
    exact mem_carrier.mpr ⟨q,hq,hx'⟩

def cut (W : Submodule R (Fin n → R)) (s : ℕ) : Submodule R (Fin n → R) :=
  Submodule.span R {b | b ∈ W ∧ (supp b).card ≤ s}

theorem cut_le (W : Submodule R (Fin n → R)) (s : ℕ) : cut W s ≤ W :=
  Submodule.span_le.mpr fun _ hb => hb.1

theorem mem_cut {b : Fin n → R} (hb : b ∈ W) (hs : (supp b).card ≤ s) :
    b ∈ cut W s :=
  Submodule.subset_span (s := {b | b ∈ W ∧ (supp b).card ≤ s}) ⟨hb,hs⟩

theorem mem_cut_carrier :
    x ∈ carrier (cut W s) ↔ ∃ b ∈ W, (supp b).card ≤ s ∧ b x ≠ 0 := by
  rw [cut,carrier_span]
  exact exists_congr fun _ => and_assoc

theorem cut_mono (W : Submodule R (Fin n → R)) (h : s ≤ t) : cut W s ≤ cut W t :=
  Submodule.span_le.mpr fun _ hb => mem_cut hb.1 (hb.2.trans h)

@[simp] theorem cut_all (W : Submodule R (Fin n → R)) : cut W n = W := by
  apply le_antisymm (cut_le W n)
  exact fun b hb => mem_cut hb ((card_le_univ _).trans_eq (Fintype.card_fin n))

@[simp] theorem carrier_cut_zero (W : Submodule R (Fin n → R)) :
    carrier (cut W 0) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨b,_,hs,hn⟩ := mem_cut_carrier.mp hx
  exact (not_lt_of_ge hs) (card_pos.mpr ⟨x,mem_supp.mpr hn⟩)

theorem cut_push (hw : ∀ b ∈ W, push R A w b ∈ V) (s : ℕ) :
    ∀ b ∈ cut W s, push R A w b ∈ cut V s := by
  suffices h : cut W s ≤ (cut V s).comap (push R A w) from fun _ hb => h hb
  apply Submodule.span_le.mpr
  rintro b ⟨hb,hc⟩
  exact mem_cut (hw b hb) ((card_push A w b).trans hc)

theorem null_cut_push (hw : A.act X w ⊆ X) (s : ℕ) :
    ∀ b ∈ cut (null R A X D) s, push R A w b ∈ cut (null R A X D) s :=
  cut_push (fun _ hb => null_push hb hw) s

theorem null_cut_survives (R : Type*) [Field R] (A : DFA ι (Fin n))
    (X : Finset (Fin n)) (D : List ι) (s : ℕ) :
    Survives A X (carrier (cut (null R A X D) s)) := by
  intro w hw x hx hu
  obtain ⟨b,hb,hx⟩ := mem_carrier.mp hx
  have hs := (mem_null.mp (cut_le _ _ hb)).2
  refine mem_carrier.mpr ⟨_,null_cut_push hw s b hb,?_⟩
  rw [push_unique hs hu]
  exact hx

end Cerny.Four
