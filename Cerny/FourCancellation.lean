module

public import Cerny.FourExchange
public import Cerny.FourAvoid
public import Cerny.FourSaturate

/-!
# Ratio four (28). Exact cancellation on every large fibre

Each successful terminal test gives a saturated extension. All the
extensions must have the same extra coordinate by the exchange
obstruction. A protected fan rules out this common extra coordinate.
-/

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

theorem choose_test {Ω : Type*} [Fintype Ω] {p : FiniteLaw Ω} {E : Ω → Prop}
    (h : 9/10 ≤ p.prob E) : ∃ i, E i := by
  have h₀ : p.mean (fun _ => 0) < p.prob E * 1 := by
    rw [p.mean_const]
    linarith only [h]
  obtain ⟨i,hi,_⟩ := p.exists_good_of_mean_lt (fun _ => le_rfl) h₀
  exact ⟨i,hi⟩

theorem cancellation (hc : Cover A X Y U H c) (ht : Tests A X U V a D Z H M)
    (hsub : Y ⊆ X) (he : c * (Kernel.wide A X D 1).card ≤ 1/100)
    (hr : A.Protected R H)
    (hf : ∀ x y, x ≠ y → A.FanAt x y R (2*M+1) H) :
    Cancels A Y D H := by
  intro b hb g hg y hs
  by_contra hn
  have hu := ht.extend hsub hb hg hs hn
  obtain ⟨_,_,q,hq,hnot,_,htest⟩ := choose_test (hu [] (Nat.zero_le _))
  have hne : y ≠ A.evalFrom q g := fun h => hnot (mem_filter.mpr ⟨hq,h.symm⟩)
  apply ht.avoid hr (hf _ _ hne)
  intro t hl
  refine (hu t hl).trans (V.law.prob_mono ?_)
  rintro i ⟨hz,q',_,hn',he',htest'⟩
  have h := no_exchange hc he htest htest' hnot hn'
  subst q'
  exact ⟨hz,he'⟩

end Cerny.Four
