module

public import Cerny.ModelBlocks
public import Cerny.PhaseModelPowers

/-!
# Common linear model (59). A fresh observation

The exclusive contributions of all observations together are bounded
by the domain dimension.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset
open scoped Classical

variable {V W κ : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W]

variable {J : ℕ} {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (F : Ω → V →ₗ[ℚ] W)

/-- The discrepancy space for one training group at its fresh test. -/
def errorSpace (v : Fin J → Ω) (i : Ω) : Submodule ℚ W :=
  exclusive (F ∘ (Fin.cons i v : Fin (J+1) → Ω)) 0

omit [FiniteDimensional ℚ V] [Fintype Ω] in
theorem errorSpace_mem {v : Fin J → Ω} {x y : V} (h : ∀ k, F (v k) x = F (v k) y) (i : Ω) :
    F i x - F i y ∈ errorSpace F v i := by
  refine ⟨x-y,mem_train.mpr ?_,?_⟩
  · intro j
    refine Fin.cases (by simp) (fun k _ => ?_) j
    simp only [Function.comp_apply,Fin.cons_succ,map_sub,h,sub_self]
  · simp

theorem errorSpace_cost (J : ℕ) :
    (p.powers J).mean (fun v => p.mean (fun i =>
      (finrank ℚ (errorSpace F v i) : ℝ))) ≤ (finrank ℚ V:ℝ) / (J+1:ℝ) := by
  let d := p.powers (J+1)
  let c (i : Fin (J+1)) (z : Fin (J+1) → Ω) := (finrank ℚ (exclusive (F ∘ z) i) : ℝ)
  have he (i : Fin (J+1)) : d.mean (c i) = d.mean (c 0) := by
    let π := Equiv.swap 0 i
    have hp : π 0 = i := Equiv.swap_apply_left _ _
    dsimp only [d]
    rw [← hp,← p.mean_perm (J+1) (c 0) π]
    apply congrArg d.mean
    funext z
    dsimp only [c]
    rw [← exclusive_perm (F ∘ z) π]
    rfl
  have hh : d.mean (fun z => ∑ i, c i z) ≤ (finrank ℚ V : ℝ) := by
    apply d.mean_le
    intro z
    dsimp only [c]
    exact_mod_cast exclusive_sum (F ∘ z)
  rw [d.mean_sum univ c] at hh
  have hc : ∑ i, d.mean (c i) = ((J:ℝ)+1)* d.mean (c 0) := by
    rw [sum_congr rfl (fun i _ => he i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp
  rw [hc] at hh
  rw [(p.powers J).mean_comm p (fun v i => (finrank ℚ (errorSpace F v i) : ℝ)),
    le_div_iff₀ (by positivity),mul_comm]
  dsimp only [d] at hh
  rw [p.mean_cons] at hh
  exact hh

end Cerny.Model
