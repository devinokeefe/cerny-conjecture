module

public import Cerny.FourPrimitive
public import Cerny.RecordsFourRefresh

/-!
# Pre-two chart. Passing the support threshold and detector through a fixed suffix

Apply the short-word detector to the new selector while keeping the
threshold originally chosen on the larger chart.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Rowan Stat

variable {n s B d L e t : ℕ} {ι : Type*} {G : Draw ι}
    {A : DFA ι (Fin n)} {b D w : List ι} {ρ E q : ℝ}

theorem ready (f : Threshold ℚ A (A.fullImage b) D s E)
    (hs : Short A (A.fullImage b) L e w) (g : Route A (A.fullImage b) G B d ρ)
    (hg : ∀ i, ∃ v, G.word i = v++b)
    (he : 2*E ≤ A.rank (b++w))
    (hq : ρ + 10*((d+e:ℕ):ℝ)/A.rank (b++w) ≤ q) (hq' : q ≤ 1/4)
    (ht : 0 < t) (hsmall : n*q^t < 1) (hr : 32*(d+e) + 4*(t*(d+e)) ≤ A.rank (b++w)) :
    let W := (cut (null ℚ A (A.fullImage b) D) s).map (push ℚ A w)
    ∃ U J, Detector A (A.fullImage (b++w)) (b++w) W U J (B+L) (d+e) t ∧
      Generated W U s ∧ W ≤ null ℚ A (A.fullImage (b++w)) D := by
  obtain ⟨hW,hc,hN⟩ := cut_suffix ℚ A b D w s
  have hy : A.fullImage (b++w) ⊆ A.fullImage b := by rw [A.fullImage_append]; exact hs.2.1
  have g' : Route A (A.fullImage (b++w)) (close G w) (B+L) (d+e) ρ := by
    rw [A.fullImage_append]
    exact hs.route g
  have hg' : ∀ i, ∃ v, (close G w).word i = v++(b++w) := by
    intro i
    obtain ⟨v,hv⟩ := hg i
    exact ⟨v,by change G.word i ++ w = _; rw [hv,List.append_assoc]⟩
  obtain ⟨U,J,u⟩ := exists_detector g' hg'
    ((carrier_mono hN).trans (carrier_null ..)) hW hq hq' ht hsmall hr
  exact ⟨U,J,u,threshold_generated f he hy hN hc u,hN⟩

end Cerny.Four
