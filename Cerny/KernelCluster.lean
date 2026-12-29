module

public import Cerny.KernelProject
public import Cerny.MarkerGrowth
public import Cerny.RecordsMarkPairs

/-!
# Evaluations. Large classes force a cluster for the growth lemma
-/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

open Real Pulse Pulse.Sequential

theorem few_wide {d : Fin n → Fin n → ℝ} {H : Finset (Fin n)} {r : ℝ}
    (hi : H ⊆ Y) (hr : 0 ≤ r) (hd : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x, 8*(near Y H d r x).card < M) :
    (((wide A Y D M).card:ℝ) - 4*(Y \ H).card)*(r/2) ≤
      ∑ x ∈ Y, localCost Y (eval A Y D) d x := by
  let f := eval A Y D
  let W := wide A Y D M
  let Z := W \ saturated Y f H
  have hz : Z ⊆ Y := fun x hx => (mem_wide.mp (mem_sdiff.mp hx).1).1
  have hcard : (W.card:ℝ) - 4*(Y \ H).card ≤ Z.card := by
    have h₁ := saturated_card f Y H
    have h₂ : W.card - (saturated Y f H).card ≤ Z.card := le_card_sdiff _ _
    rw [sub_le_iff_le_add]
    exact_mod_cast (show W.card ≤ Z.card + 4*(Y \ H).card by omega)
  refine le_trans (mul_le_mul_of_nonneg_right hcard (by positivity)) ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hz ?_)
  · apply sum_le_sum
    intro x hx
    obtain ⟨hw,he⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hw⟩ := mem_wide.mp hw
    rw [class_eq] at hw
    apply local_wide (Subset.refl Y) hr hd hy (show M < (part Y f (f x)).card from hw)
      _ (hs x)
    rw [inter_eq_right.mpr hi]
    exact le_of_not_gt fun h => he (mem_filter.mpr ⟨hy,h⟩)
  intro x _ _
  exact div_nonneg (sum_nonneg fun y _ => hd x y) (Nat.cast_nonneg _)

variable {R L : Draw ι} {δ ε : ℝ}

theorem cluster {H : Finset (Fin n)}
    (hf : ∀ x ∈ H, δ ≤ Marker.freq A Y L (A.evalFrom x w) (A.evalFrom x w))
    (hi : Set.InjOn (fun x => A.evalFrom x w) ↑H)
    (h : M ≤ 8*(near Y H (fun x y => Marker.dist A (eval A Y D) R b
      (A.evalFrom x w) (A.evalFrom y w)) (ε/2) x).card) :
    ∃ U : Finset (Fin n), (M:ℝ)/8 ≤ U.card ∧
      (∀ y ∈ U, δ ≤ Marker.freq A Y L y y) ∧
      ∀ y ∈ U, ∀ z ∈ U, Marker.dist A (eval A Y D) R b y z ≤ ε := by
  let F := near Y H (fun x y => Marker.dist A (eval A Y D) R b
    (A.evalFrom x w) (A.evalFrom y w)) (ε/2) x
  have hsub : F ⊆ H := (filter_subset _ _).trans inter_subset_right
  refine ⟨A.act F w,?_,?_,?_⟩
  · rw [(A.card_act_eq_iff F w).mpr (hi.mono hsub),div_le_iff₀ (by norm_num : (0:ℝ)<8),mul_comm]
    exact_mod_cast h
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := A.mem_act.mp hy
    exact hf i (hsub hi)
  intro y hy z hz
  obtain ⟨i,hi,rfl⟩ := A.mem_act.mp hy
  obtain ⟨j,hj,rfl⟩ := A.mem_act.mp hz
  have hsymm (p q : Fin n) :
      Marker.dist A (eval A Y D) R b p q = Marker.dist A (eval A Y D) R b q p := by
    unfold Marker.dist
    congr 1
    funext k
    exact propext ne_comm
  refine (Marker.dist_triangle _ _ _ _ _ _ (A.evalFrom x w)).trans ?_
  rw [hsymm (A.evalFrom i w),hsymm (A.evalFrom j w)]
  exact (add_le_add (mem_filter.mp hi).2 (mem_filter.mp hj).2).trans_eq (add_halves _)

end Cerny.Kernel
