module

public import Cerny.ChartLaw

/-! # Simultaneous finite extraction for a loss and one test per state -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Finset

theorem fix_sample {n : ℕ} {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)
    (f : Ω → ℝ) (g : Fin n → Ω → ℝ) {ω : ℝ}
    (hn : 4 ≤ n) (hw : 16*(n:ℝ)^2*ω < 1)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ x i, 0 ≤ g x i)
    (hf' : p.mean f ≤ ω) (hg' : ∀ x, p.mean (g x) ≤ ω) :
    ∃ i, f i ≤ 1/3 ∧ ∀ x, g x i ≤ 1/(n:ℝ) := by
  have hω := (p.mean_nonneg hf).trans hf'
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [hn']
  obtain ⟨i,hi⟩ := p.exists_le_mean (fun i => 3*f i + (n:ℝ)*(∑ x, g x i))
  rw [p.mean_add, p.mul_mean, p.mul_mean, p.mean_sum] at hi
  have hm : ∑ x, p.mean (g x) ≤ (n:ℝ)*ω := by
    simpa using sum_le_sum (s:=univ) (fun x _ => hg' x)
  have hbound : 3*f i + (n:ℝ)*(∑ x, g x i) < 1 := calc
    _ ≤ 3*ω + (n:ℝ)*((n:ℝ)*ω) := hi.trans (add_le_add
      (mul_le_mul_of_nonneg_left hf' (by norm_num)) (mul_le_mul_of_nonneg_left hm hp.le))
    _ = (3 + (n:ℝ)^2)*ω := by ring
    _ ≤ 16*(n:ℝ)^2*ω := mul_le_mul_of_nonneg_right (by nlinarith only [hn']) hω
    _ < 1 := hw
  refine ⟨i,?_,?_⟩
  · linarith only [hbound, mul_nonneg hp.le (sum_nonneg (s:=univ) (fun x _ => hg x i))]
  intro x
  apply (le_div_iff₀ hp).mpr
  have ht := single_le_sum (f:=fun y => g y i) (fun y _ => hg y i) (mem_univ x)
  linarith only [mul_le_mul_of_nonneg_left ht hp.le, hbound, hf i]

end Cerny.Model
