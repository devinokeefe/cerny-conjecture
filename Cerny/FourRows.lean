module

public import Cerny.KernelSpace

/-!
# Pre-two chart. The linear selector kernel

Selector rows are rational before a residue field is chosen. Word
transport and the support arguments apply over any field.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module
open scoped Classical

variable {n : ℕ} {ι : Type*} {R : Type*} [Field R]
    {A : DFA ι (Fin n)} {X Y : Finset (Fin n)} {D w : List ι}
    {b : Fin n → R} {x : Fin n}

/-- Nonzero coordinates in the original set of states. -/
def supp (b : Fin n → R) : Finset (Fin n) := univ.filter fun x => b x ≠ 0

@[simp] theorem mem_supp : x ∈ supp b ↔ b x ≠ 0 := by simp [supp]

theorem supp_sub : supp b ⊆ X ↔ ∀ x ∉ X, b x = 0 := by
  constructor
  · exact fun h i hi => Classical.byContradiction fun hu => hi (h (mem_supp.mpr hu))
  · exact fun h i hi => Classical.byContradiction fun hu => (mem_supp.mp hi) (h i hu)

/-- Sum the incoming coefficients on each word fibre. -/
def push (R : Type*) [Field R] (A : DFA ι (Fin n)) (w : List ι) :
    (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun b y := ∑ x, if A.evalFrom x w = y then b x else 0
  map_add' b c := by
    funext y
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split <;> simp
  map_smul' c b := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun x _ => by split <;> simp

theorem push_apply (w : List ι) (b : Fin n → R) (x : Fin n) :
    push R A w b x = ∑ y, if A.evalFrom y w = x then b y else 0 := rfl

@[simp] theorem push_nil (b : Fin n → R) : push R A [] b = b := by
  funext y
  rw [push_apply,sum_eq_single y]
  · simp
  · intro z _ h
    simp [h]
  · simp

theorem push_append (w v : List ι) (b : Fin n → R) :
    push R A (w ++ v) b = push R A v (push R A w b) := by
  funext y
  have pair (f : Fin n → R) :
      (∑ z, push R A w b z * f z) = ∑ x, b x * f (A.evalFrom x w) := by
    simp only [push_apply, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  simpa [push_apply, DFA.evalFrom_of_append, mul_ite] using
    (pair (fun z => if A.evalFrom z v = y then 1 else 0)).symm

theorem supp_push (hb : supp b ⊆ X) (w : List ι) :
    supp (push R A w b) ⊆ A.act X w := by
  apply supp_sub.mpr
  intro y hy
  rw [push_apply]
  apply sum_eq_zero
  intro x _
  split
  · rename_i he
    exact supp_sub.mp hb x fun hx => hy (A.mem_act.mpr ⟨x,hx,he⟩)
  · rfl

theorem card_push (A : DFA ι (Fin n)) (w : List ι) (b : Fin n → R) :
    (supp (push R A w b)).card ≤ (supp b).card :=
  (card_le_card (supp_push (A := A) (b := b) Subset.rfl w)).trans (A.card_act_le _ _)

theorem push_unique (hb : supp b ⊆ X)
    (hu : UniqueOrigin X (fun y => A.evalFrom y w) x) :
    push R A w b (A.evalFrom x w) = b x := by
  rw [push_apply,sum_eq_single x]
  · simp
  · intro y _ hy
    split
    · rename_i he
      exact supp_sub.mp hb y fun h => hy (hu y h he)
    · rfl
  · simp

/-- The full selector kernel, with support restricted to X. -/
def null (R : Type*) [Field R] (A : DFA ι (Fin n)) (X : Finset (Fin n)) (D : List ι) :
    Submodule R (Fin n → R) where
  carrier := {b | (∀ v, push R A (v ++ D) b = 0) ∧ supp b ⊆ X}
  zero_mem' := ⟨fun _ => map_zero _,supp_sub.mpr fun _ _ => rfl⟩
  add_mem' := by
    rintro b c ⟨hb,hb'⟩ ⟨hc,hc'⟩
    exact ⟨fun v => by rw [map_add,hb,hc,add_zero],supp_sub.mpr fun x hx => by
      rw [Pi.add_apply,supp_sub.mp hb' x hx,supp_sub.mp hc' x hx,add_zero]⟩
  smul_mem' := by
    rintro d b ⟨hb,hb'⟩
    exact ⟨fun v => by rw [map_smul,hb,smul_zero], supp_sub.mpr fun x hx => by
      rw [Pi.smul_apply,supp_sub.mp hb' x hx,smul_zero]⟩

theorem mem_null :
    b ∈ null R A X D ↔ (∀ v, push R A (v ++ D) b = 0) ∧ supp b ⊆ X := Iff.rfl

theorem realNull {b : Fin n → ℝ} :
    b ∈ null ℝ A X D ↔ b ∈ Kernel.space A X D := Iff.rfl

theorem null_push (hb : b ∈ null R A X D) (hw : A.act X w ⊆ Y) :
    push R A w b ∈ null R A Y D := by
  obtain ⟨h,h'⟩ := mem_null.mp hb
  refine mem_null.mpr ⟨fun v => ?_, (supp_push h' w).trans hw⟩
  rw [← push_append, ← List.append_assoc]
  exact h _

end Cerny.Four
