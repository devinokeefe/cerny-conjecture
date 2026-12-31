module

public import Cerny.Selector

/-!
# Case B, Part 3.1. A finite list of selector exponents

Modified copy of `Cerny/Selector.lean`. `eventually_local` and `eventually_list` become
`local_at` and `list_at`, with the four size conditions as hypotheses.
`exists_uniform_selector` becomes `uniform_selector_at`: the lower endpoint is the explicit
`selectorMin δ = 1 / 200000 / 4096 ^ ⌈1/δ⌉`, the price exponent is any `η ≤ selectorMin δ / 2`,
and the size conditions replace `n₀`. `initial_cost` is unchanged and used from the original.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Selector

open Cerny Cerny.Selector

universe u

variable {n : ℕ} {P δ β a η : ℝ}

/-- The lower endpoint of the selector exponents in `Cerny.Selector.exists_uniform_selector`. -/
def selectorMin (δ : ℝ) : ℝ := 1 / 200000 / (4096 : ℝ) ^ ⌈1 / δ⌉₊

/-- Local form. The two inequalities need only hold for prefixes and
suffixes through floor(n^(2−a)). -/
theorem local_at (hδ : 0 < δ) (hβ : 0 < β) (ha : 0 < a)
    (hmax : 4096 ^ ⌈1 / δ⌉₊ * a < 1 / 100000) (hn : 1 < n) (h₀ : 8 ≤ (n : ℝ) ^ a)
    (h₁ : 32 / δ < (n : ℝ) ^ a) (h₂ : 4 / (δ * β) < (n : ℝ) ^ a) :
    ∀ (ι : Type u) (A : DFA ι (Fin n)) (P η : ℝ) (w : List ι),
      A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
      δ * n ≤ (A.rank w : ℝ) → η < a → 0 ≤ P → P ≤ (n : ℝ) ^ η →
      (∀ v : List ι, v.length ≤ ⌊(n : ℝ) ^ (2 - a)⌋₊ →
        (A.rank w : ℝ) - A.rank (w ++ v) ≤ P / (n : ℝ) ^ 2 * v.length ∧
        (A.rank w : ℝ) - A.rank (v ++ w) ≤ P / (n : ℝ) ^ 2 * v.length) →
      ∃ j : ℕ, j < ⌈1 / δ⌉₊ ∧ Nonempty (A.PrivateSelector β (4096 ^ j * a)) := by
  intro ι A P η w hc hs hclass hd hη hP hp h
  have hinit := initial_cost (n := n) (by exact_mod_cast hn) hη hP hp
  have hsmall := A.no_loss_of_loss_lt_one (div_nonneg hP (sq_nonneg _)) hinit h
  rw [div_lt_iff₀' hδ] at h₁
  rw [div_lt_iff₀' (mul_pos hδ hβ)] at h₂
  exact A.exists_privateSelector_of_no_loss hc hs hclass hδ hβ ha hmax h₀ h₁ h₂ hd hsmall

theorem list_at (hδ : 0 < δ) (hβ : 0 < β) (ha : 0 < a)
    (hmax : 4096 ^ ⌈1 / δ⌉₊ * a < 1 / 100000) (hn : 1 < n) (h₀ : 8 ≤ (n : ℝ) ^ a)
    (h₁ : 32 / δ < (n : ℝ) ^ a) (h₂ : 4 / (δ * β) < (n : ℝ) ^ a) :
    ∀ (ι : Type u) (A : DFA ι (Fin n)) (P η : ℝ) (w : List ι),
      η < a → A.PhaseInput δ β η P w →
      ∃ j : ℕ, j < ⌈1 / δ⌉₊ ∧ Nonempty (A.PrivateSelector β (4096 ^ j * a)) := by
  intro ι A P η w hη h
  exact local_at.{u} hδ hβ ha hmax hn h₀ h₁ h₂ ι A P η w h.strong h.sync h.classes h.dense hη
    (zero_le_one.trans h.one_le) h.price_le
    (fun v _ => ⟨h.opt.loss_append v, h.opt.loss_prepend v⟩)

theorem selectorMin_pos (δ : ℝ) : 0 < selectorMin δ := by
  unfold selectorMin; positivity

/-- Quantifier order matching PhaseBound, retaining the chosen private
selector for use in subsequent tests. -/
theorem uniform_selector_at (hδ : 0 < δ) (hβ : 0 < β) (hη : η ≤ selectorMin δ / 2)
    (hn : 1 < n) (h₀ : 8 ≤ (n : ℝ) ^ selectorMin δ)
    (h₁ : 32 / δ < (n : ℝ) ^ selectorMin δ) (h₂ : 4 / (δ * β) < (n : ℝ) ^ selectorMin δ) :
    ∀ (ι : Type u) (A : DFA ι (Fin n)) (P : ℝ) (w : List ι),
      A.PhaseInput δ β η P w →
      ∃ θ : ℝ, selectorMin δ ≤ θ ∧ θ < 1 / 100000 ∧ Nonempty (A.PrivateSelector β θ) := by
  let k := ⌈1 / δ⌉₊
  let t := (4096 : ℝ) ^ k
  have ht : 0 < t := by unfold t; positivity
  let a := 1 / 200000 / t
  have ha : 0 < a := by unfold a; positivity
  have hmax : (4096 : ℝ) ^ ⌈1 / δ⌉₊ * a < 1 / 100000 := by
    change t * (1 / 200000 / t) < _
    rw [mul_div_cancel₀ _ ht.ne']
    norm_num
  intro ι A P w h
  obtain ⟨j, hj, hsel⟩ := list_at.{u} hδ hβ ha hmax hn h₀ h₁ h₂ ι A P η w
    (hη.trans_lt (half_lt_self ha)) h
  exact ⟨4096 ^ j * a, le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4096)),
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1 : ℝ) ≤ 4096) hj.le) ha.le).trans_lt hmax, hsel⟩

end Cerny.Effective.Selector
