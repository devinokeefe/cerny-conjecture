module

public import Cerny.FourRows
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pre-two chart. Rationality of support and coordinate separation

A rational-linear functional on ℝ preserves all zero-fibre equations
at once. It can retain any one chosen nonzero reading.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module
open scoped Classical

variable {n : ℕ} {ι R S : Type*} [Field R] [Field S]
    {A : DFA ι (Fin n)} {X : Finset (Fin n)} {D : List ι}
    {b : Fin n → R} {x y : Fin n}

theorem push_map (f : R →+ S) (A : DFA ι (Fin n)) (w : List ι) (b : Fin n → R) :
    push S A w (f ∘ b) = f ∘ push R A w b := by
  funext x
  simp only [push_apply,Function.comp_apply,map_sum]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem map_null (f : R →+ S) (hb : b ∈ null R A X D) :
    f ∘ b ∈ null S A X D := by
  obtain ⟨h,h'⟩ := mem_null.mp hb
  refine mem_null.mpr ⟨fun v => ?_,supp_sub.mpr fun x hx => ?_⟩
  · rw [push_map,h]
    funext x
    simp
  · simp [supp_sub.mp h' x hx]

theorem map_rat {b : Fin n → ℚ} (hb : b ∈ null ℚ A X D) :
    (fun i => (b i : ℝ)) ∈ Kernel.space A X D :=
  realNull.mp (map_null (algebraMap ℚ ℝ).toAddMonoidHom hb)

theorem rational_at {b : Fin n → ℝ} (hb : b ∈ Kernel.space A X D) (hx : b x ≠ 0) :
    ∃ q ∈ null ℚ A X D, q x ≠ 0 ∧ supp q ⊆ rowSupport b := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero ℚ hx
  refine ⟨f ∘ b, map_null f.toAddMonoidHom (realNull.mpr hb),hf,?_⟩
  apply supp_sub.mpr
  intro i hi
  simp only [mem_rowSupport,ne_eq,not_not] at hi
  simp [hi]

theorem rational_different {b : Fin n → ℝ} (hb : b ∈ Kernel.space A X D) (hx : b x ≠ b y) :
    ∃ q ∈ null ℚ A X D, q x ≠ q y := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero ℚ (sub_ne_zero.mpr hx)
  rw [map_sub] at hf
  exact ⟨f ∘ b,map_null f.toAddMonoidHom (realNull.mpr hb),sub_ne_zero.mp hf⟩

end Cerny.Four
