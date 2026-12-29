module

public import Cerny.PhaseDiffuseSample

/-!
# G10. A common alphabet for short transcripts of a permutation response
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

variable {n B N : ℕ} {M : Fin n → Fin n → ℝ} {r t E : ℝ} {π : Equiv.Perm (Fin n)}

structure Coding (M : Fin n → Fin n → ℝ) (r t E : ℝ) (N B : ℕ) : Prop where
  npos : 0 < n
  cap : 0 < r
  nonneg : ∀ x y, 0 ≤ M x y
  peak : ∀ x y, M x y ≤ r
  few : (n : ℝ)^2 * Real.exp (-(N:ℝ) * (t / (n*r))) ≤ 1/2
  errors : (N:ℝ) * (E / (n*r)) < (B:ℝ)/2

namespace Coding

variable (c : Coding M r t E N B)
include c

theorem transcript (he : dist M (twist M π) ≤ E) :
    ∃ z : Fin N → Probe n (levels M r),
      (∀ x y, t ≤ rowDist M x y → ∃ j, actual M (z j) x ≠ actual M (z j) y) ∧
      ∃ T : Finset (Fin n), T.card ≤ B ∧
        ∀ x, x ∉ T → ∀ j, actual M (z j) (π x) = predicted M (z j) x := by
  classical
  obtain ⟨p, h₁, h₂⟩ := probe_law M π c.npos c.cap c.nonneg c.peak
  let X := univ.filter fun xy : Fin n × Fin n => t ≤ rowDist M xy.1 xy.2
  let P := fun xy : Fin n × Fin n =>
    fun e : Probe n (levels M r) => actual M e xy.1 ≠ actual M e xy.2
  have hpos := mul_pos (Nat.cast_pos.mpr c.npos) c.cap
  have hp (xy : Fin n × Fin n) (h : xy ∈ X) : t / (n*r) ≤ p.prob (P xy) := by
    unfold P
    rw [h₁]
    exact div_le_div_of_nonneg_right (mem_filter.mp h).2 hpos.le
  have hf : (X.card : ℝ) * Real.exp (-(N:ℝ) * (t / (n*r))) ≤ 1/2 := by
    apply le_trans _ c.few
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hx : X.card ≤ n^2 := (card_le_univ _).trans_eq (by simp [sq])
    exact_mod_cast hx
  have hcost : (N:ℝ) * p.mean (mistakes M π) < (B:ℝ)/2 := by
    rw [h₂]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right he hpos.le) (Nat.cast_nonneg _)) c.errors
  obtain ⟨z, hz, hw⟩ := sample p X P N (mistakes M π)
    (fun _ => sum_nonneg (fun _ _ => flag_nonneg _)) hp hf hcost
  refine ⟨z, fun x y h => hz (x,y) (mem_filter.mpr ⟨mem_univ _, h⟩), ?_⟩
  let R := fun x j => actual M (z j) (π x) ≠ predicted M (z j) x
  let T := univ.filter fun x => ∃ j, R x j
  refine ⟨T, ?_, ?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ hw.le
    unfold T mistakes
    rw [← Sparse.flag_sum, sum_comm]
    apply sum_le_sum
    intro x _
    by_cases h : ∃ j, R x j
    · obtain ⟨j, hj⟩ := h
      apply le_trans _ (single_le_sum (f := fun j => flag (R x j))
        (fun y _ => flag_nonneg _) (mem_univ j))
      rw [flag_of_true hj]
      exact flag_le_one _
    rw [flag_of_false h]
    exact sum_nonneg fun _ _ => flag_nonneg _
  intro x hx j
  by_contra hh
  exact hx (mem_filter.mpr ⟨mem_univ _, j, hh⟩)

end Coding

end Cerny.Diffuse
