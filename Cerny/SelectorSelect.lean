module

public import Cerny.SelectorRoutes
public import Cerny.SelectorPricing

/-!
# Case B, Parts 3.4–3.6. Both private tests with one list budget

The common integer cap, number of draws and route horizon are
specified in the conclusion. The resulting CompressionData serves
both tests of the finite count theorem. No price assumption beyond
the displayed bounds on P and E enters this step.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales.Sizes

open Lists

variable {α : Type*} {n : ℕ} {A : DFA α (Fin n)} {β θ r R P E : ℝ}
    {d c w : List α}

theorem select (h : Sizes n r R) (hr : r = (n : ℝ) ^ (θ / 200))
    (hR : R = (n : ℝ) ^ (θ / 8)) (hθ : 0 ≤ θ)
    (hp : 1 ≤ P) (hp' : P ≤ r) (he : 1 ≤ E) (he' : E ≤ r)
    (hn : (n : ℝ) ≤ r * A.rank w) (S : A.PrivateSelector β θ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hd : A.CompressionWord (A.fullImage w) θ 32 d)
    (hd' : A.CompressionWord (A.fullImage w) θ 180 c)
    (hprot : A.Protected (A.fullImage w) (horizon n R)) :
    LetterBounds S d R ∧
    ∃ U : Budget A (A.fullImage w) d (reserve n R) (marks R),
      CompressionData U P E θ ∧ U.J = path n R ∧ U.M = lists R ∧ U.N = cap R := by
  obtain ⟨U, hu, hj, hm, hn', hb⟩ := h.tuple_budget hR hn S hc hs hd hd' hprot
  have ht := h.letter_bounds hR hθ S hd
  refine ⟨ht, U, ⟨zero_le_one.trans hp, he, hp'.trans_eq hr, he'.trans_eq hr, ?_,
    hθ, ?_, hd, ?_, ?_, ?_, ?_, h.cost_bad he he' hn⟩, hj, hm, hn'⟩
  · exact (show (23 : ℝ) ≤ 1000000 by norm_num).trans (h.minor.trans_eq hr)
  · rw [hj]
    exact (Nat.le_add_right _ _).trans ht.twice
  · rw [hu]
    exact hd'
  · rw [hn']
    exact h.first_cap hR hθ
  · rw [hb]
    exact h.second_cap hR hθ
  · rw [hb]
    exact h.origin_cap he he'

end Cerny.Phase.Scales.Sizes
