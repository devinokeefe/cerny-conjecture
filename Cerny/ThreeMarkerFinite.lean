module

public import Cerny.ThreeMarkerSum

/-!
# First tree (9) and selector pulses (8). Finite marker conclusion

One marker code works for every eligible list. The dependence on the
list occurs only in the total cost of failed count tests.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Finset Stat _root_.Cerny.Triple.Tree
open scoped Classical

variable {n K B H J R T : ℕ} {ι : Type*} {Ω : Type} [Fintype Ω]
    {A : DFA ι (Fin n)} {Y Z B₀ : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' : Fin n → ℝ} {e d M E : ℝ} {D h : List ι}
    {p : FiniteLaw Ω} {C : Ω → Finset (Finset (Fin n))}

theorem finite (a : Data A Y G ρ ρ' Z B₀ h B K e d)
    (t : Terminal A Y D ρ ρ' p C H M E e)
    (hn : 0 < n) (he : 0 ≤ e) (hd : 0 ≤ d) (hE : 0 ≤ E) (hj : 0 < J)
    (hs : (5*e)^J * (candidates n K).card < 1)
    (hroom : (J+J+2)*B + T ≤ H) :
    ∃ m : Code ι, m.words.card ≤ (J+1)^(J+J) ∧
      (∀ w ∈ m.words, A.act Y w ⊆ Y ∧ w.length ≤ (J+J+1)*B) ∧
      ∀ L : Finset (List ι), (∀ v ∈ L, A.act Y v ⊆ Y ∧ v.length ≤ T) →
        (Y.card:ℝ)/3 ≤ M/3 + 100*(1+2*(((J+1)^(J+J):ℕ):ℝ))*L.card*E +
        n*(3*e+2*R*e) + d*(Kernel.wide A Y D R).card + (m.large A Y L R).card := by
  obtain ⟨m,c⟩ := a.marker he hj hs
  refine ⟨m,c.size,fun w hw => ⟨c.inside w hw,c.length w hw⟩,?_⟩
  intro L hL
  obtain ⟨f,hf,hc⟩ := count a t c hroom hL
  have hsum := Incidence.sum_flags a t hn he hd f hf m L R
  have hprice : 100*(1+2*(m.words.card:ℝ))*L.card*E ≤
      100*(1+2*(((J+1)^(J+J):ℕ):ℝ))*L.card*E := by
    gcongr
    exact c.size
  have hmis (i) : (Y.card:ℝ) ≤ M + 3*((C i).card:ℝ) := by
    refine le_trans ?_ (add_le_add (t.miss i) le_rfl)
    exact_mod_cast (show Y.card ≤ Y.card - 3*(C i).card + 3*(C i).card by omega)
  let s := fun i j => ∑ x ∈ Y, (flag (Active A Y B₀ ρ (f x) (G.word j) (C i) x) +
    flag (Agree A Y m L (C i) x))
  have hl : (Y.card:ℝ)/3 - M/3 - 100*(1+2*(m.words.card:ℝ))*L.card*E ≤
      p.mean (fun i => G.law.mean (s i)) := by
    apply p.le_mean
    intro i
    apply G.law.le_mean
    intro j
    dsimp only [s]
    linarith only [hmis i,hc i j]
  linarith only [hl.trans hsum,hprice]

end Cerny.Triple
