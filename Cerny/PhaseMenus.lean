module

public import Cerny.PhaseCount
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.EquivFin

/-!
# B.4. Counting possible comparisons
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset Real

/-- B.4.47. Encode a set of at most j labels as j optional labels. -/
theorem bounded_sets_card (Q : Type*) [Fintype Q] (j : ℕ) :
    Fintype.card (BoundedSets Q j) ≤ (Fintype.card Q + 1) ^ j := by
  classical
  have he (S : BoundedSets Q j) : Nonempty (↥S.val ↪ Fin j) :=
    Function.Embedding.nonempty_of_card_le (by simpa using S.property)
  let e (S : BoundedSets Q j) := Classical.choice (he S)
  let code (S : BoundedSets Q j) (i : Fin j) : Option Q :=
    if h : ∃ x, e S x = i then some h.choose.val else none
  have hc (S : BoundedSets Q j) (x : Q) :
      x ∈ S.val ↔ ∃ i, code S i = some x := by
    constructor
    · intro h
      let y : S.val := ⟨x,h⟩
      have hh : ∃ z, e S z = e S y := ⟨y,rfl⟩
      refine ⟨e S y, ?_⟩
      rw [show code S (e S y) = some hh.choose.val by simp [code],
        (e S).injective hh.choose_spec]
    · rintro ⟨i,hi⟩
      unfold code at hi
      split at hi
      · next hh =>
        rw [← Option.some.inj hi]
        exact hh.choose.property
      · contradiction
  have hi : Function.Injective code := by
    intro S T h
    apply Subtype.ext
    ext x
    rw [hc S x, hc T x, h]
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option] using
    Fintype.card_le_of_injective code hi

variable {n m j : ℕ} {T V : Type*} [Fintype T] [Fintype V]

lemma pattern_card (m : ℕ) (ht : Fintype.card T ≤ n ^ 3) :
    Fintype.card (Pattern m T) ≤ (n + 1) ^ (4 * m) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
    Fintype.card_prod, Fintype.card_bool, pow_mul]
  apply Nat.pow_le_pow_left _ m
  nlinarith [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]

lemma request_card (hn : 1 ≤ n) (hm : m ≤ n) (ht : Fintype.card T ≤ n ^ 3)
    (hv : Fintype.card V ≤ (n + 1) ^ (m + 1)) :
    16 * Fintype.card (V × Fin m × Pattern m T × T) ≤ (n + 1) ^ (5 * m + 9) := by
  have ha : 16 ≤ (n + 1) ^ 4 := by
    exact Nat.pow_le_pow_left (show 2 ≤ n + 1 by omega) 4
  have hb : Fintype.card T ≤ (n + 1) ^ 3 :=
    ht.trans (Nat.pow_le_pow_left (Nat.le_succ _) 3)
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hc : m ≤ (n + 1) ^ 1 := by rw [pow_one]; omega
  apply (Nat.mul_le_mul ha
    (Nat.mul_le_mul hv (Nat.mul_le_mul hc (Nat.mul_le_mul (pattern_card m ht) hb)))).trans
  simp only [← pow_add]
  exact le_of_eq (by congr 1; omega)

/-- B.4.48. The numerical condition absorbing the comparison menu.
m and j are both allowed to grow. -/
theorem menu_budget {U : ℝ} (hn : 1 ≤ n) (hm : m ≤ n) (ht : Fintype.card T ≤ n ^ 3)
    (hv : Fintype.card V ≤ (n + 1) ^ (m + 1))
    (hu : (5 * (m : ℝ) + 9) * log (n + 1) ≤ U) :
    MenuBudget V m T U := by
  let C := Fintype.card (V × Fin m × Pattern m T × T)
  have h₁ : 16 * (C : ℝ) ≤ (n + 1 : ℝ) ^ (5 * m + 9) := by
    exact_mod_cast request_card hn hm ht hv
  have h₂ : (n + 1 : ℝ) ^ (5 * m + 9) ≤ exp U := by
    rw [← log_le_iff_le_exp (by positivity), log_pow]
    push_cast
    exact hu
  have he := h₁.trans h₂
  change (C : ℝ) * (4 * exp (-U)) ≤ _
  rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith


lemma singleton_menu {U : ℝ} (hn : 1 ≤ n) (hm : m ≤ n)
    (ht : Fintype.card T ≤ n ^ 3)
    (hu : (5 * (m : ℝ) + 9) * log (n + 1) ≤ U) :
    MenuBudget (Fin m) m T U := by
  apply menu_budget hn hm ht _ hu
  rw [Fintype.card_fin]
  exact (show m ≤ (n + 1) ^ 1 by rw [pow_one]; omega).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

lemma group_menu {U : ℝ} (hn : 1 ≤ n) (hm : m ≤ n) (hj : j ≤ m)
    (ht : Fintype.card T ≤ n ^ 3)
    (hu : (5 * (m : ℝ) + 9) * log (n + 1) ≤ U) :
    MenuBudget (BoundedSets (Fin n) j × Fin n) m T U := by
  apply menu_budget hn hm ht _ hu
  rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
  have h := bounded_sets_card (Fin n) j
  rw [Fintype.card_fin] at h
  exact Nat.mul_le_mul (h.trans (Nat.pow_le_pow_right (by omega) hj)) (Nat.le_succ _)

end Cerny.Phase.Game
