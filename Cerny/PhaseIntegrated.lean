module

public import Cerny.PhaseMenus
public import Cerny.PhaseSignalPrice

/-!
# B.4. Transformation count with the price comparisons exposed
-/

@[expose] public section

namespace Cerny.Phase

open Game Lists Real

variable {n m k H L j W Z N : ℕ} {α : Type*} {A : DFA α (Fin n)}
    {w d b : List α} {p : Fin n} {E B δ K Y R V θ P : ℝ} {price : ℕ → ℝ}

/-- B.4.49. The only price losses used beyond the prior are through
the indicated lengths after each possible terminal. This version can
therefore be used with the local terminal barrier as well. -/
theorem integrated_count (menu : A.HitMenu b p)
    (U : Budget A (A.fullImage w) d H j) (hc : CompressionData U P E θ)
    (hw : 1 + P / (n : ℝ) ^ 2 * w.length ≤ E)
    (hW : W + U.J ≤ limit n θ)
    (hL : 2 * n + N + b.length ≤ L)
    (hlen : m * L ≤ W) (hr : j < A.rank w)
    (hP : A.Protected (A.fullImage w) (H + m * L))
    (hs : A.Protected (A.fullImage w) (W + Z + d.length))
    (hp : A.Private (A.fullImage b) p (H + m * L + Z))
    (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hgap : 4 * K * U.energy * (1 + Y) < δ ^ 2)
    (hmenu : (5 * (m : ℝ) + 9) * log (n + 1) ≤ Y) (hmn : m ≤ n) (hjm : j ≤ m)
    (hR : 200 ≤ R) (hj' : (j : ℝ) ≤ R)
    (hk : R ^ 40 ≤ (k : ℝ)) (hlog : log (n + 1 : ℝ) ≤ R ^ 2)
    (hV : V ≤ R ^ 34) (hM : 2 * (2 * E) + j * (m * (2 * δ)) < (j : ℝ) / 3)
    (hm : k * j ≤ m) (hsmall : m * (2 * δ) < 1)
    (hz : 2 * B ≤ Z)
    (hprior : PriorEstimate (record A w W price E B) V)
    (hfloor : ∀ l : ℕ, P / (n : ℝ) ^ 2 * l ≤ price l)
    (h₁ : ∀ g : Datum A (Origins A w) price E B,
      LossThrough A w (P / (n : ℝ) ^ 2) (g.terminal.length + 2 * limit n θ))
    (h₂ : LossThrough A w (P / (n : ℝ) ^ 2) (w.length + 2 * limit n θ)) :
    K * log (A.shortMaps N).card ≤ (n : ℝ) * log n := by
  have ht : Fintype.card (Buttons menu) ≤ n ^ 3 := by
    simpa only [Fintype.card_fin] using card_buttons menu
  have hn : 1 ≤ n := U.marks.trans (hjm.trans hmn)
  have hD : 0 ≤ U.energy := by unfold Budget.energy; positivity
  have hd : d.length ≤ H := (Nat.le_add_right _ _).trans U.safe
  exact finite_count menu hL hlen hd hr hP hs hp hK hD hδ hgap
    (singleton_menu hn hmn ht hmenu) (group_menu hn hmn hjm ht hmenu)
    hR (by exact_mod_cast U.marks) hj' hk hlog hV hM hm hsmall hz hprior
    (fun g => hc.test_one g (hfloor _) (h₁ g)) (hc.test_two hw hW h₂)

end Cerny.Phase
