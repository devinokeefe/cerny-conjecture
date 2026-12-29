module

public import Cerny.PhasePrivateColumn

/-!
# B.3.6. Terminal counts on distinct labels

The total absolute discrepancy is twice the missing mass or less. The
intermediate set is allowed to have lost rank before the terminal test.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Lists

open Finset

theorem hits_deviation {I Q : Type*} [Fintype I] [DecidableEq Q] (f : I → Q)
    (S : Finset Q) (hs : univ.image f ⊆ S) (hi : Fintype.card I ≤ S.card) :
    ∑ y ∈ S, |hits f y - 1| ≤ 2 * ((S.card : ℝ) - (univ.image f).card) := by
  have hm : ∑ y ∈ S \ univ.image f, |hits f y - 1| =
      (S.card : ℝ) - (univ.image f).card := by
    calc
      _ = ∑ _ ∈ S \ univ.image f, (1 : ℝ) := by
        apply sum_congr rfl
        intro y hy
        simp [hits_zero f (mem_sdiff.mp hy).2]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hs,
          Nat.cast_sub (card_le_card hs)]
  have hh : ∑ y ∈ univ.image f, |hits f y - 1| =
      (Fintype.card I : ℝ) - (univ.image f).card := by
    calc
      _ = ∑ y ∈ univ.image f, (hits f y - 1) :=
        sum_congr rfl fun _ hy => abs_of_nonneg (sub_nonneg.mpr (hits_ge_one f hy))
      _ = _ := by rw [sum_sub_distrib, hits_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [← sum_sdiff hs, hm, hh]
  linarith [Nat.cast_le (α := ℝ) |>.mpr hi]

variable {α Q : Type*} [DecidableEq Q] {A : DFA α Q}
    {T S Y : Finset Q}

theorem tested_deviation (w : List α) (φ : Q → Q) (h₁ : Set.InjOn φ ↑T)
    (h₂ : ∀ x ∈ T, φ x ∈ S) (h₃ : A.act Y w ⊆ S)
    (hy : Y.card ≤ S.card) :
    ∑ x ∈ T, |(∑ y ∈ Y, flag (A.evalFrom y w = φ x)) - 1| ≤
      2 * ((S.card : ℝ) - (A.act Y w).card) := by
  let f (y : Y) := A.evalFrom y.val w
  have he : univ.image f = A.act Y w := by
    ext z
    simp only [mem_image, mem_univ, true_and, DFA.mem_act, f]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  have hT : T.image φ ⊆ S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h₂ x hx
  have h := hits_deviation f S (he ▸ h₃) (by simpa using hy)
  rw [he] at h
  apply le_trans _ h
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hT (fun y _ _ => abs_nonneg _))
  rw [sum_image h₁]
  exact le_of_eq (sum_congr rfl fun x _ => by
    rw [hits, sum_coe_sort Y (fun y => flag (A.evalFrom y w = φ x))])

end Cerny.Phase.Lists
