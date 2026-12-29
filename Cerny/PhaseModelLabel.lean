module

public import Cerny.PhaseModelCoverInput

/-! # (56). Choosing one physical label before routing -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Finset
open scoped Classical

universe u

variable {n H s : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a v w h : List ι} {L R : Draw ι} {ε δ : ℝ}

variable {α e : ℝ}

theorem flag_sum (X : Finset (Fin n)) :
    ∑ i, flag (i ∈ X) = (X.card:ℝ) := by
  rw [← show (univ.filter fun i => i ∈ X).card = X.card by simp]
  have ht : ∑ i, flag (i ∈ X) = ∑ _i ∈ univ.filter (fun i => i ∈ X), (1:ℝ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ X <;> simp [h]
  rw [ht,sum_const,nsmul_eq_mul,mul_one]

theorem choose_label (p b : Fin n → ℝ)
    (hn : 0 < (n:ℝ)) (ha : 0 < α) (he : 0 ≤ e)
    (hp : ∀ x, p x ≤ 1) (hb : ∀ x, 0 ≤ b x)
    (h₁ : α/2*n ≤ ∑ x, p x) (h₂ : ∑ x, b x ≤ e*n) :
    ∃ x, α/4 ≤ p x ∧ b x ≤ 4*e/α := by
  let X := univ.filter fun x => α/4 ≤ p x
  have hu : ∑ x, p x ≤ ∑ x, (α/4 + flag (x ∈ X)) := by
    apply sum_le_sum
    intro x _
    by_cases h : α/4 ≤ p x
    · rw [flag_of_true (show x ∈ X from mem_filter.mpr ⟨mem_univ _,h⟩)]
      linarith only [hp x,ha]
    exact le_trans (le_of_not_ge h) (le_add_of_nonneg_right (flag_nonneg _))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,flag_sum] at hu
  have hx : α/4*n ≤ X.card := by linarith only [h₁,hu]
  have hpos : X.Nonempty :=
    card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hx))
  by_contra! h
  have hl : ∑ _x ∈ X, 4*e/α < ∑ x ∈ X, b x :=
    sum_lt_sum_of_nonempty hpos fun x hx => h x (mem_filter.mp hx).2
  rw [sum_const,nsmul_eq_mul] at hl
  have hh := hl.trans_le ((sum_le_sum_of_subset_of_nonneg
    (subset_univ X) (fun x _ _ => hb x)).trans h₂)
  rw [← mul_div_assoc,div_lt_iff₀ ha] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hx he]

end Cerny.Model
