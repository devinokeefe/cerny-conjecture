module

public import Cerny.FourRank
public import Cerny.FourClasses

/-!
# Simultaneous counts (40)–(41). Rank lost by all classes combined

The errors are the dimension of the small subspace and the rank
lost by a single push. They are paid once over the whole generating
family.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module
open scoped Classical

variable {n s : ℕ} {ι R : Type*} [Field R] {A : DFA ι (Fin n)}
    {a v w : List ι} {S : Finset (Fin n)}
    {V W U : Submodule R (Fin n → R)}

def defect (W : Submodule R (Fin n → R)) (f : (Fin n → R) →ₗ[R] (Fin n → R)) : ℕ :=
  finrank R ↥(W ⊓ LinearMap.ker f)

theorem defect_add (W : Submodule R (Fin n → R)) (f : (Fin n → R) →ₗ[R] (Fin n → R)) :
    finrank R (W.map f) + defect W f = finrank R W :=
  finrank_map_ker ..

theorem defect_mono (h : V ≤ W) (f : (Fin n → R) →ₗ[R] (Fin n → R)) :
    defect V f ≤ defect W f :=
  Submodule.finrank_mono (inf_le_inf h le_rfl)

theorem projRank_loss (h : V ≤ W) (S : Finset (Fin n)) :
    finrank R V ≤ projRank V S + (finrank R W - projRank W S) := by
  have hm : spaceOn V Sᶜ ≤ spaceOn W Sᶜ := fun _ hb => ⟨h hb.1,hb.2⟩
  have hl := Submodule.finrank_mono hm
  have h₁ := projRank_add W S
  have h₂ := projRank_add V S
  omega

theorem source_le (A : DFA ι (Fin n)) (W U : Submodule R (Fin n → R)) (s : ℕ) (w : List ι) :
    Submodule.span R (source A W U s w) ≤ W :=
  Submodule.span_le.mpr fun _ hb => hb.1.mem

theorem source_push_le (A : DFA ι (Fin n)) (W U : Submodule R (Fin n → R)) (s : ℕ)
    (w : List ι) :
    (Submodule.span R (source A W U s w)).map (push R A w) ≤ W := by
  apply Submodule.map_le_iff_le_comap.mpr
  exact Submodule.span_le.mpr fun _ hb => hb.2.mem

theorem source_upper (q : Generated W U s)
    (hw : ∀ b ∈ W, push R A w b ∈ W) (hv : ∀ b ∈ U, push R A w b ∈ U) :
    W.map (push R A w) ≤
      (Submodule.span R (source A W U s w)).map (push R A w) ⊔ U := by
  let V := (Submodule.span R (source A W U s w)).map (push R A w)
  apply Submodule.map_le_iff_le_comap.mpr
  apply le_trans q.span.ge
  apply Submodule.span_le.mpr
  rintro b ⟨hb,hs⟩
  change push R A w b ∈ V ⊔ U
  by_cases hu : push R A w b ∈ U
  · exact (show U ≤ V ⊔ U from le_sup_right) hu
  have hlow := q.least _ (hw b hb) hu
  have hl := card_push A w b
  have hb' : Primitive W U s b := by
    refine ⟨hb,?_,by omega⟩
    intro h
    exact hu (hv _ h)
  have hsrc : b ∈ source A W U s w := ⟨hb',hb'.survive q (hw _ hb) hu⟩
  exact (show V ≤ V ⊔ U from le_sup_left) ⟨b,Submodule.subset_span hsrc,rfl⟩

theorem source_dim (q : Generated W U s)
    (hw : ∀ b ∈ W, push R A w b ∈ W) (hv : ∀ b ∈ U, push R A w b ∈ U) :
    finrank R W ≤ finrank R ((Submodule.span R (source A W U s w)).map (push R A w)) +
      finrank R U + defect W (push R A w) := by
  have hi := Submodule.finrank_mono (source_upper q hw hv)
  have hj := Submodule.finrank_sup_add_finrank_inf_eq
    ((Submodule.span R (source A W U s w)).map (push R A w)) U
  have hk := defect_add W (push R A w)
  omega

end Cerny.Four
