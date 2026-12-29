module

public import Cerny.RecordsStopTargets

/-!
# Subquadratic mixing. Product recursion with disjoint choices

U denotes the whole product and P the mean proper prefix.
The first command is chosen only after fixing the future law.
The chosen branch has 1/8 of conditional success to spare, which
pays for exactly the additional step of the comparison.
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

def Balance (A : DFA ι (Fin n)) (b : List ι) (C k : ℕ) (U P : Draw ι) : Prop :=
  ∀ x y, k * U.mean (apart A x y) ≤
    8 * n * C * U.mean (seen A b x y) + k * P.mean (charge A b C x y)

theorem apart_bound (U : Draw ι) (A : DFA ι (Fin n)) (x y : Fin n) :
    U.mean (apart A x y) ≤ 1 := U.law.mean_le (fun _ => flag_le_one _)

theorem Balance.step (h : Balance A b C k U P) (hk : k ≤ n*C)
    (hs : Step A b C U W) :
    Balance A b C (k+1) (W.append U) (join k (W.append P) (Draw.pure [])) := by
  intro x y
  rw [Nat.cast_add,Nat.cast_one,mean_join,Draw.mean_pure]
  let g (v : List ι) := (8 * (n:ℝ) * C * U.mean (fun u => seen A b x y (v ++ u)) +
    k * P.mean (fun u => charge A b C x y (v ++ u))) -
    k * U.mean (fun u => apart A x y (v ++ u))
  have hn (v : List ι) : 0 ≤ g v := by
    simp only [g,sub_nonneg,seen_append,charge_append,apart_append]
    exact h _ _
  have he (v : List ι) (hv : 1/4 ≤ U.mean (fun u => seen A b x y (v ++ u))) :
      (n:ℝ)*C ≤ g v := by
    have h₁ : 0 ≤ P.mean (fun u => charge A b C x y (v ++ u)) :=
      P.law.mean_nonneg (fun _ => charge_nonneg ..)
    have h₂ : U.mean (fun u => apart A x y (v ++ u)) ≤ 1 :=
      U.law.mean_le (fun _ => flag_le_one _)
    have h₃ : (k:ℝ) ≤ (n:ℝ)*C := by exact_mod_cast hk
    unfold g
    linarith only [h₃, mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (n:ℝ)*C),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h₁,
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k)]
  have hgap : (W.append U).mean (apart A x y) ≤ W.mean g + charge A b C x y [] := by
    have hn' : 0 ≤ W.mean g := W.law.mean_nonneg (fun _ => hn _)
    have hh := charge_nonneg A b C x y []
    by_cases heq : x = y
    · have hz : (W.append U).mean (apart A x y) = 0 := by
        subst y
        have hh' : apart A x x = fun _ => 0 := by funext v; simp [apart,flag]
        rw [hh',Draw.mean_const]
      rw [hz]
      exact add_nonneg hn' hh
    by_cases hc : charge A b C x y [] < 1
    · exact (apart_bound _ _ _ _).trans ((hs x y heq hc g hn he).trans
        (le_add_of_nonneg_right hh))
    exact (apart_bound _ _ _ _).trans ((not_lt.mp hc).trans (le_add_of_nonneg_left hn'))
  have hg : W.mean g = (8 * (n:ℝ) * C * (W.append U).mean (seen A b x y) +
      k * (W.append P).mean (charge A b C x y)) -
      k * (W.append U).mean (apart A x y) := by
    rw [Draw.mean_append,Draw.mean_append,Draw.mean_append]
    simp only [g, Draw.mean, FiniteLaw.mean_sub, FiniteLaw.mean_add, FiniteLaw.mul_mean]
  linarith only [hgap,hg]

theorem product (h : PairChoice A b H L) (hk : k ≤ n*C) (hL : k*L ≤ H) :
    ∃ U P : Draw ι, Through U (k*L) ∧ Through P (k*L) ∧ Balance A b C k U P := by
  induction k with
  | zero =>
    refine ⟨Draw.pure [],Draw.pure [],fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,?_⟩
    intro x y
    have hh : 0 ≤ seen A b x y [] := flag_nonneg _
    simp only [Draw.mean_pure,Nat.cast_zero,zero_mul,add_zero]
    positivity
  | succ k ih =>
    have hk' : k ≤ n*C := by omega
    rw [Nat.succ_mul] at hL ⊢
    obtain ⟨U,P,hu,hp,hb⟩ := ih hk' (by omega)
    obtain ⟨W,hw,hs⟩ := step_exists h (hu.mono (by omega)) C
    rw [add_comm (k*L)]
    exact ⟨_,_,hw.append hu,(hw.append hp).join (fun _ => Nat.zero_le _) k,hb.step hk' hs⟩

end Cerny.Short
