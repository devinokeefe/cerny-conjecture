module

public import Cerny.KernelCluster

/-!
# Evaluations. Bounding a larger class by its spread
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

theorem extraction {B d : ℕ} {δ ε : ℝ} (hn : 1 ≤ (n:ℝ))
    (hδ : 0 ≤ δ) (he : 0 ≤ ε) (h : Marker.Stable A (A.fullImage b) B ε)
    (hloss : ∀ v : List ι, v.length ≤ 2*B →
      A.rank b - (A.act (A.fullImage b) (v++b)).card ≤ d)
    (hw : 2*d*(log n+1) <
      (((wide A (A.fullImage b) D M).card:ℝ) - 4*(2*d+δ*n))*(ε/4)) :
    let Y := A.fullImage b
    let P := eval A Y D
    ∃ L R : Draw ι, ∃ U : Finset (Fin n),
      (∀ j, Y.card - (A.act Y (R.word j ++ b)).card ≤ d) ∧
      (∀ x y, x ≠ y → ∀ w : List ι, w.length ≤ n →
        ε < Marker.freq A Y L x y → A.evalFrom x w ≠ A.evalFrom y w) ∧
      (∀ x y, ∀ w : List ι, w.length ≤ n →
        Marker.freq A Y L x y * (Marker.dist A P R b (A.evalFrom x w) (A.evalFrom y w) -
          Marker.dist A P R b x y) ≤ ε) ∧
      (M:ℝ)/8 ≤ U.card ∧ (∀ x ∈ U, δ ≤ Marker.freq A Y L x x) ∧
      ∀ x ∈ U, ∀ y ∈ U, Marker.dist A P R b x y ≤ ε := by
  let Y := A.fullImage b
  let P := eval A Y D
  obtain ⟨L,R,hL,hR,hi,hmetric⟩ := h.pairs P b
  obtain ⟨w,hw',H,hH,hcount,hinj,hfreq⟩ :=
    fixed_prefix A Y L hδ hL hloss
  let r := fun x y => Marker.dist A P R b (A.evalFrom x w) (A.evalFrom y w)
  have hnear : ∃ x, M ≤ 8*(near Y H r (ε/2) x).card := by
    by_contra! hs
    have hl := few_wide (D := D) (A := A) (d := r) hH
      (by positivity : 0 ≤ ε/2) (fun _ _ => R.law.prob_nonneg _) hs
    have hret (j) : A.act Y (w ++ (R.word j ++ b)) ⊆ Y := by
      rw [← List.append_assoc]
      exact (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset _ _)
    have hd (j) : Y.card - (A.act Y (w ++ (R.word j ++ b))).card ≤ d := by
      rw [← List.append_assoc]
      apply hloss
      rw [List.length_append]
      have := hR j
      omega
    have hh := hl.trans (disagreement (D := D) hn hret hd)
    apply hw.not_ge
    refine le_trans ?_ hh
    rw [show ε/2/2 = ε/4 by ring]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hcount (by norm_num))) (by positivity)
  obtain ⟨x,hx⟩ := hnear
  obtain ⟨U,hu,hf,hc⟩ := cluster (D := D) hfreq hinj hx
  refine ⟨L,R,U,?_,hi,hmetric,hu,hf,hc⟩
  exact fun j => hloss _ ((hR j).trans (by omega))

end Cerny.Kernel
