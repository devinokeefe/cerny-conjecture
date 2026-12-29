module

public import Cerny.RecordsStopBlend

/-!
# Subquadratic mixing. A deterministic public list of probes
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

namespace Probe

variable {Ω σ : Type*} [Fintype Ω] [Fintype σ]

def copies (d : FiniteLaw Ω) (k : ℕ) : FiniteLaw (Fin k → Ω) where
  wt s := ∏ i, d.wt (s i)
  nonneg _ := Finset.prod_nonneg fun _ _ => d.nonneg _
  sum_eq_one := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin k => Ω) (fun _ i => d.wt i)]
    simp only [d.sum_eq_one,Finset.prod_const_one]

theorem all (d : FiniteLaw Ω) (k : ℕ) (E : Ω → Prop) :
    (copies d k).prob (fun s => ∀ i, E (s i)) = (d.prob E)^k := by
  classical
  have h (s : Fin k → Ω) : (copies d k).wt s * flag (∀ i, E (s i)) =
      ∏ i, (d.wt (s i) * flag (E (s i))) := by
    rw [Finset.prod_mul_distrib]
    change (∏ i, d.wt (s i)) * _ = _
    congr 1
    by_cases hs : ∀ i, E (s i)
    · rw [flag_of_true hs]
      exact (Finset.prod_eq_one fun i _ => flag_of_true (hs i)).symm
    obtain ⟨i,hi⟩ := not_forall.mp hs
    rw [flag_of_false hs]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (flag_of_false hi)).symm
  unfold FiniteLaw.prob FiniteLaw.mean
  simp_rw [h]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Ω)
    (fun _ i => d.wt i * flag (E i))]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem menu (d : FiniteLaw Ω) (E : σ → Ω → Prop)
    {ε : ℝ} (hsize : Fintype.card σ * Real.exp (-ε*k) < 1) :
    ∃ s : Fin k → Ω, ∀ x : σ, (∀ i, ¬ E x (s i)) → d.prob (E x) ≤ ε := by
  classical
  let S := Finset.univ.filter fun x => ε < d.prob (E x)
  let test := fun x (s : Fin k → Ω) => ∀ i, ¬ E x (s i)
  have h (x : σ) (hx : x ∈ S) :
      (copies d k).prob (test x) ≤ Real.exp (-ε*k) := by
    have he : ε < d.prob (E x) := (Finset.mem_filter.mp hx).2
    unfold test
    rw [all d k (fun i => ¬ E x i), d.prob_not]
    have hx' : 1 - d.prob (E x) ≤ Real.exp (-ε) := by
      linarith only [he,Real.add_one_le_exp (-ε)]
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (d.prob_le_one _)) hx' _
  have hbad : (copies d k).prob (fun s => ∃ x ∈ S, test x s) < 1 := by
    apply lt_of_le_of_lt ((copies d k).prob_exists_le_sum S test) _
    apply lt_of_le_of_lt (Finset.sum_le_sum h) _
    rw [Finset.sum_const,nsmul_eq_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr S.card_le_univ) (Real.exp_pos _).le) hsize
  obtain ⟨s,hs⟩ := (copies d k).exists_le_mean (fun s => flag (∃ x ∈ S, test x s))
  have hgood : ¬ ∃ x ∈ S, test x s := by
    intro hh
    rw [flag_of_true hh] at hs
    exact not_lt_of_ge hs hbad
  exact ⟨s,fun x hx => le_of_not_gt fun hh =>
    hgood ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,hx⟩⟩

end Probe

end Cerny.Short
