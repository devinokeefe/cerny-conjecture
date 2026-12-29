module

public import Cerny.FourLift

/-! # Ratio four (28). A nonzero large fibre forces saturation and one extra label -/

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

theorem saturate (hsub : Y ⊆ X) (hb : b ∈ Kernel.space A Y D)
    (hy : T ⊆ Y) (ht : T ⊆ cell A X (w++D) z)
    (hsize : 3 ≤ T.card) (hne : ∑ x ∈ T, b x ≠ 0)
    (hcap : (cell A X (w++D) z).card ≤ 4)
    (hl : 9/10 ≤ U.law.prob (fun j => (cell A X (U.word j ++ (w++D)) z).card ≤ 4)) :
    ∃ q ∈ Y, q ∉ T ∧ insert q T = cell A X (w++D) z ∧
      Saturated A X Y U D (insert q T) := by
  let C := cell A X (w++D) z
  have hh : ∑ x ∈ C, b x = 0 := by
    have hz := congrFun (hb.1 w) z
    rw [DFA.pushRow_apply] at hz
    unfold C cell
    rw [sum_filter]
    refine Eq.trans ?_ hz
    apply sum_subset (subset_univ _)
    intro x _ hx
    rw [Kernel.zero hb (fun h => hx (hsub h)),ite_self]
  have hv : ∃ q ∈ Y, q ∈ C ∧ q ∉ T := by
    by_contra! hs
    refine hne (Eq.trans (sum_subset ht ?_) hh)
    intro q hq hnot
    exact Kernel.zero hb fun h => hnot (hs q h hq)
  obtain ⟨q,hq,hqc,hnot⟩ := hv
  have hs : insert q T ⊆ C := insert_subset hqc ht
  have h₁ : 4 ≤ (insert q T).card := by rw [card_insert_of_notMem hnot]; omega
  have he := eq_of_subset_of_card_le hs (hcap.trans h₁)
  exact ⟨q,hq,hnot,he,insert_subset hq hy,
    le_antisymm ((card_le_card hs).trans hcap) h₁,w,z,he,hl⟩

theorem Tests.extend (ht : Tests A X U V a D Z H M)
    (hsub : Y ⊆ X) (hb : b ∈ Kernel.space A Y D)
    (hg : g.length ≤ 2*H)
    (hs : 3 ≤ (cell A Y g y).card) (hne : ∑ x ∈ cell A Y g y, b x ≠ 0)
    (t : List ι) (hl : t.length ≤ H) :
    9/10 ≤ V.law.prob fun i =>
      A.evalFrom (A.evalFrom y t) (V.word i ++ (a ++ D)) ∈ Z ∧
      ∃ q ∈ Y, q ∉ cell A Y g y ∧
        A.evalFrom (A.evalFrom (A.evalFrom q g) t) (V.word i ++ (a ++ D)) =
          A.evalFrom (A.evalFrom y t) (V.word i ++ (a ++ D)) ∧
        Saturated A X Y U D (insert q (cell A Y g y)) := by
  refine le_trans (ht.good (g++t) (by rw [List.length_append]; omega)
    (A.evalFrom y t)) (V.law.prob_mono ?_)
  intro i hi
  obtain ⟨hz,hcap,hu⟩ := hi
  let z := A.evalFrom (A.evalFrom y t) (V.word i ++ (a ++ D))
  let w := (g++t)++(V.word i++a)
  have hw : w++D = (g++t)++(V.word i++(a++D)) := by simp [w]
  have hh : cell A Y g y ⊆ cell A X (w++D) z := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hsub hx,by simp only [hw,DFA.evalFrom_of_append,he,z]⟩
  have hc : (cell A X (w++D) z).card ≤ 4 := by rw [hw]; exact hcap z hz
  have hv : 9/10 ≤ U.law.prob fun j =>
      (cell A X (U.word j ++ (w++D)) z).card ≤ 4 := by
    rw [hw]
    exact hu.trans (U.law.prob_mono fun _ h => h z hz)
  obtain ⟨q,hq,hn,he,het⟩ := saturate hsub hb (filter_subset _ _) hh hs hne hc hv
  refine ⟨hz,q,hq,hn,?_,het⟩
  have hq' := (mem_filter.mp (he ▸ mem_insert_self q (cell A Y g y) :
    q ∈ cell A X (w++D) z)).2
  simpa only [hw,DFA.evalFrom_of_append,z] using hq'

end Cerny.Four
