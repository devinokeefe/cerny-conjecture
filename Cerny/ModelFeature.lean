module

public import Cerny.FourRational
public import Cerny.FourRank

/-!
# Common linear model (56). Sampled coordinate readings

A reading is a linear functional on W. Coefficients are indexed by
the sampled physical states, so no basis of W or choice of coordinates
for its dual is needed.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset
open scoped Classical

variable {n : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {I : Finset (Fin n)} {w : List ι} {W : Submodule ℚ (Fin n → ℚ)}

abbrev Feature (W : Submodule ℚ (Fin n → ℚ)) := Dual ℚ W

abbrev Coef (I : Finset (Fin n)) := I → ℚ

def coord (W : Submodule ℚ (Fin n → ℚ)) (x : Fin n) : Feature W :=
  (LinearMap.proj x).comp W.subtype

@[simp] theorem coord_apply (W : Submodule ℚ (Fin n → ℚ)) (x : Fin n) (b : W) :
    coord W x b = b.val x := rfl

def read (A : DFA ι (Fin n)) (W : Submodule ℚ (Fin n → ℚ)) (I : Finset (Fin n))
    (w : List ι) : Coef I →ₗ[ℚ] Feature W :=
  ∑ x : I, (LinearMap.proj x).smulRight (coord W (A.evalFrom x.val w))

theorem read_apply (c : Coef I) :
    read A W I w c = ∑ x : I, c x • coord W (A.evalFrom x.val w) := by
  simp [read,LinearMap.sum_apply]

@[simp] theorem read_single (A : DFA ι (Fin n)) (W : Submodule ℚ (Fin n → ℚ))
    (w : List ι) (x : I) :
    read A W I w (Pi.single x 1) = coord W (A.evalFrom x.val w) := by
  rw [read_apply,sum_eq_single x]
  · simp
  · intro y _ h
    simp [h]
  · simp

theorem read_evaluated (c : Coef I) (b : W) :
    read A W I w c b = ∑ x : I, c x * b.val (A.evalFrom x.val w) := by
  rw [read_apply,LinearMap.sum_apply]
  simp

theorem read_rank (A : DFA ι (Fin n)) (W : Submodule ℚ (Fin n → ℚ))
    (I : Finset (Fin n)) (w : List ι) :
    projRank W (A.act I w) ≤ finrank ℚ (LinearMap.range (read A W I w)) := by
  let L := LinearMap.range (read A W I w)
  have hle : L.dualCoannihilator.map W.subtype ≤ spaceOn W (A.act I w)ᶜ := by
    rintro _ ⟨b,hb,rfl⟩
    refine mem_spaceOn.mpr ⟨b.property,supp_sub.mpr fun x hx => ?_⟩
    obtain ⟨i,hi,rfl⟩ := A.mem_act.mp (by simpa using hx)
    have hmem : coord W (A.evalFrom i w) ∈ L :=
      ⟨Pi.single (⟨i,hi⟩:I) 1,read_single A W w ⟨i,hi⟩⟩
    exact (Submodule.mem_dualCoannihilator b).mp hb _ hmem
  have he := (Submodule.equivMapOfInjective W.subtype W.subtype_injective
    L.dualCoannihilator).finrank_eq
  have hd := he.trans_le (Submodule.finrank_mono hle)
  have hs := Subspace.finrank_add_finrank_dualCoannihilator_eq L
  rw [projRank,Nat.sub_le_iff_le_add]
  exact hs.ge.trans (add_le_add le_rfl hd)

def Fits (A : DFA ι (Fin n)) (W : Submodule ℚ (Fin n → ℚ)) (I : Finset (Fin n))
    {κ : Type*} (f : κ → List ι) (x : Fin n) : Prop :=
  ∃ c : Coef I, ∀ j, read A W I (f j) c = coord W (A.evalFrom x (f j))

end Cerny.Model
