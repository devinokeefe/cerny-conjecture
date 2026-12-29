module

public import Cerny.SelectorLocal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Case B, Part 3.1. A finite list of selector exponents

Choose the lower endpoint before the price exponent. The size threshold
is uniform in every alphabet, automaton and price. The bounded rank-loss
form only uses words through the first compulsory budget.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Selector

universe u

variable {n : ℕ} {P δ β a η : ℝ}

theorem initial_cost (hn : (1 : ℝ) < n) (hη : η < a)
    (hP : 0 ≤ P) (hp : P ≤ (n : ℝ) ^ η) :
    P / (n : ℝ) ^ 2 * ⌊(n : ℝ) ^ (2 - a)⌋₊ < (1 : ℝ) := by
  have h0 : (0 : ℝ) < n := zero_lt_one.trans hn
  have hlt := hp.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn hη)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
    (div_nonneg hP (sq_nonneg _)))
  rw [Real.rpow_sub h0, Real.rpow_two]
  have he : P / (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / (n : ℝ) ^ a) = P / (n : ℝ) ^ a := by
    field_simp
  rw [he]
  exact (div_lt_one (by positivity)).mpr hlt

/-- Local form. The two inequalities need only hold for prefixes and
suffixes through floor(n^(2−a)). -/
theorem eventually_local (hδ : 0 < δ) (hβ : 0 < β) (ha : 0 < a)
    (hmax : 4096 ^ ⌈1 / δ⌉₊ * a < 1 / 100000) :
    ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) (A : DFA ι (Fin n)) (P η : ℝ) (w : List ι),
      A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
      δ * n ≤ (A.rank w : ℝ) → η < a → 0 ≤ P → P ≤ (n : ℝ) ^ η →
      (∀ v : List ι, v.length ≤ ⌊(n : ℝ) ^ (2 - a)⌋₊ →
        (A.rank w : ℝ) - A.rank (w ++ v) ≤ P / (n : ℝ) ^ 2 * v.length ∧
        (A.rank w : ℝ) - A.rank (v ++ w) ≤ P / (n : ℝ) ^ 2 * v.length) →
      ∃ j : ℕ, j < ⌈1 / δ⌉₊ ∧ Nonempty (A.PrivateSelector β (4096 ^ j * a)) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlim.eventually (eventually_ge_atTop 8),
    hlim.eventually (eventually_gt_atTop (32 / δ)),
    hlim.eventually (eventually_gt_atTop (4 / (δ * β)))] with n hn h₀ h₁ h₂
  intro ι A P η w hc hs hclass hd hη hP hp h
  have hinit := initial_cost (n := n) (by exact_mod_cast hn) hη hP hp
  have hsmall := A.no_loss_of_loss_lt_one (div_nonneg hP (sq_nonneg _)) hinit h
  rw [div_lt_iff₀' hδ] at h₁
  rw [div_lt_iff₀' (mul_pos hδ hβ)] at h₂
  exact A.exists_privateSelector_of_no_loss hc hs hclass hδ hβ ha hmax h₀ h₁ h₂ hd hsmall

theorem eventually_list (hδ : 0 < δ) (hβ : 0 < β) (ha : 0 < a)
    (hmax : 4096 ^ ⌈1 / δ⌉₊ * a < 1 / 100000) :
    ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) (A : DFA ι (Fin n)) (P η : ℝ) (w : List ι),
      η < a → A.PhaseInput δ β η P w →
      ∃ j : ℕ, j < ⌈1 / δ⌉₊ ∧ Nonempty (A.PrivateSelector β (4096 ^ j * a)) := by
  filter_upwards [eventually_local.{u} hδ hβ ha hmax] with n hn
  intro ι A P η w hη h
  exact hn ι A P η w h.strong h.sync h.classes h.dense hη (zero_le_one.trans h.one_le)
    h.price_le (fun v _ => ⟨h.opt.loss_append v, h.opt.loss_prepend v⟩)

/-- Quantifier order matching PhaseBound, retaining the chosen private
selector for use in subsequent tests. -/
theorem exists_uniform_selector (hδ : 0 < δ) (hβ : 0 < β) :
    ∃ θmin η₀ : ℝ, 0 < θmin ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ (ι : Type u) (A : DFA ι (Fin n)) (P : ℝ) (w : List ι),
          A.PhaseInput δ β η P w →
          ∃ θ : ℝ, θmin ≤ θ ∧ θ < 1 / 100000 ∧ Nonempty (A.PrivateSelector β θ) := by
  let k := ⌈1 / δ⌉₊
  let t := (4096 : ℝ) ^ k
  have ht : 0 < t := by unfold t; positivity
  let a := 1 / 200000 / t
  have ha : 0 < a := by unfold a; positivity
  have hmax : (4096 : ℝ) ^ ⌈1 / δ⌉₊ * a < 1 / 100000 := by
    change t * (1 / 200000 / t) < _
    rw [mul_div_cancel₀ _ ht.ne']
    norm_num
  refine ⟨a, a / 2, ha, half_pos ha, ?_⟩
  intro η _ hη
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 (eventually_list.{u} hδ hβ ha hmax)
  refine ⟨n₀, ?_⟩
  intro n hsize ι A P w h
  obtain ⟨j, hj, hsel⟩ := hn n hsize ι A P η w (hη.trans_lt (half_lt_self ha)) h
  exact ⟨4096 ^ j * a, le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4096)),
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1 : ℝ) ≤ 4096) hj.le) ha.le).trans_lt hmax, hsel⟩

end Cerny.Selector
