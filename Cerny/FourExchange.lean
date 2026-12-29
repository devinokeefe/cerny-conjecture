module

public import Cerny.FourLift
public import Cerny.KernelTransferOne

/-! # Ratio four (28). Simultaneous lift and the exchange obstruction -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan Diffuse
open scoped Classical

universe u

variable {n H M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z R T T' : Finset (Fin n)} {w v g t a D : List ι}
    {x y z q q' : Fin n} {U V : Draw ι} {c : ℝ}
    {b : Fin n → ℝ}

theorem Saturated.lift (h : Saturated A X Y U D T)
    (hc : Cover A X Y U H c) (he : c * (Kernel.wide A X D 1).card ≤ 1/100)
    (hq : q ∈ T) :
    U.law.prob (fun j => ¬ GoodLift A X D (U.word j) q) < 1/2 := by
  obtain ⟨hy,hsize,w,z,ht,hw⟩ := h
  let E := Kernel.wide A X D 1
  let F := fun j => ∃ x ∈ T, x ∉ A.act X (U.word j)
  let G := fun j => ∃ x ∈ E, A.evalFrom x (U.word j) = q
  let K := fun j => (cell A X (U.word j ++ (w++D)) z).card ≤ 4
  have hf : U.law.prob F ≤ 4*(1/1000) := by
    refine (U.law.prob_exists_le_sum T (fun x j => x ∉ A.act X (U.word j))).trans ?_
    have hl (x) (hx : x ∈ T) : U.law.prob (fun j => x ∉ A.act X (U.word j)) ≤ 1/1000 := by
      rw [U.law.prob_not]
      linarith only [hc.hit x (hy hx)]
    exact (sum_le_sum hl).trans_eq (by simp [hsize])
  have hg : U.law.prob G ≤ 1/100 := by
    refine (U.law.prob_exists_le_sum E (fun x j => A.evalFrom x (U.word j) = q)).trans ?_
    refine le_trans (sum_le_sum (fun x _ => hc.atom x q)) ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact he
  have hk : U.law.prob (fun j => ¬ K j) ≤ 1/10 := by
    rw [U.law.prob_not]
    change 9/10 ≤ U.law.prob K at hw
    linarith only [hw]
  refine lt_of_le_of_lt (U.law.prob_mono (Q:=fun j => F j ∨ (G j ∨ ¬ K j)) ?_) ?_
  · intro j hbad
    by_contra! hh
    exact hbad (goodLift_of_cap (fun x hx => by
      by_contra h'
      exact hh.1 ⟨x,hx,h'⟩) hsize ht hh.2.2 hq fun x hx he' => hh.2.1 ⟨x,hx,he'⟩)
  · have h₁ := U.law.prob_or_le F (fun j => G j ∨ ¬ K j)
    have h₂ := U.law.prob_or_le G (fun j => ¬ K j)
    linarith only [hf,hg,hk,h₁,h₂]

theorem no_exchange (hc : Cover A X Y U H c)
    (he : c * (Kernel.wide A X D 1).card ≤ 1/100)
    (h : Saturated A X Y U D (insert q T))
    (h' : Saturated A X Y U D (insert q' T))
    (hq : q ∉ T) (hq' : q' ∉ T) : q = q' := by
  have heq : Kernel.eval A X D q = Kernel.eval A X D q' := by
    apply Kernel.eval_eq.mpr
    intro b hb
    have h₁ := h.zero hb
    have h₂ := h'.zero hb
    rw [sum_insert hq] at h₁
    rw [sum_insert hq'] at h₂
    linarith only [h₁,h₂]
  let F := fun j z => GoodLift A X D (U.word j) z
  have hg : ∃ j, F j q ∧ F j q' := by
    by_contra hn
    have hu : 1 ≤ U.law.prob (fun j => ¬ F j q ∨ ¬ F j q') := by
      apply U.law.le_mean
      intro j
      have hv : ¬ F j q ∨ ¬ F j q' := or_iff_not_imp_left.mpr fun hf hg =>
        hn ⟨j,not_not.mp hf,hg⟩
      exact (flag_of_true hv).symm.le
    have hh := hu.trans (U.law.prob_or_le _ _)
    unfold F at hh
    linarith only [hh,h.lift hc he (mem_insert_self ..),h'.lift hc he (mem_insert_self ..)]
  obtain ⟨j,⟨x,hx,hxe,hxr,hxu⟩,⟨y,hy,hye,_,hyu⟩⟩ := hg
  rw [← hxe,← hye] at heq
  have ht := Kernel.nonwide hx hxr hy (Kernel.previous (hc.returns j) hxu hyu heq)
  rw [← hxe,← hye,ht]

end Cerny.Four
