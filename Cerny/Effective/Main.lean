module

public import Cerny.Effective.Gauge
public import Cerny.Effective.Records
public import Cerny.Effective.CaseB
public import Cerny.Effective.CaseAFinal

/-!
# An explicit rate for reset thresholds

The main theorem: there is an absolute constant `C` such that every synchronizing automaton
on `n ≥ 3` states, over any finite alphabet, has a reset word of length at most
`C n^3 / log log n`.

It follows from the threshold form `n₀(ε) = exp (exp (c/ε))` of O'Keefe's uniform subcubic
bound (`Cerny.uniformSubcubic`), and from the cubic bound `DFA.resetThreshold_le_cube`.
The threshold form comes from a strict record (`record_step`) and the exclusion of large
strict records (`record_exclusion`), which combines Case B (`flat_drop`) and Case A
(`caseA_exclusion`).
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

/-- Large strict records do not exist: an explicit form of the contradiction in O'Keefe's
proof, with threshold `exp (exp (c/ζ))`. -/
theorem record_exclusion :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → ∀ m : ℕ, huge c ζ ≤ m →
      ∀ (γ : Type u) [Fintype γ] (C : DFA γ (Fin m)),
        C.StrictRecord ζ → ζ * (m : ℝ) ^ 3 ≤ C.resetThreshold → False := by
  obtain ⟨KB, hKB, hB⟩ := flat_drop.{u}
  obtain ⟨KA, hKA, hA⟩ := caseA_exclusion.{u}
  obtain ⟨c₁, hc₁, h₁⟩ := big_expo_le_huge KB (2 * KB)
  obtain ⟨c₂, hc₂, h₂⟩ := big_expo_le_huge KA (KB + KA)
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, fun ζ hζ hζ4 m hm γ _ C hrec hslow => ?_⟩
  have hζ1 : ζ ≤ 1 := by linarith
  -- Case B: a drop at margin δ = expo KB ζ, above big KB (expo (2 KB) ζ)
  have hd := hB ζ hζ hζ4 m ((h₁ ζ hζ hζ1).trans ((huge_mono hζ (le_max_left _ _)).trans hm))
    γ C hrec hslow
  -- Case A: no drop at margin δ above big KA (δ · expo KA ζ) = big KA (expo (KB + KA) ζ)
  refine hA ζ (expo KB ζ) hζ hζ4 (expo_pos _ _) (expo_le_quarter hKB hζ hζ4) m ?_ γ C hrec
    hslow hd
  rw [expo_mul]
  exact (h₂ ζ hζ hζ1).trans ((huge_mono hζ (le_max_right _ _)).trans hm)

/-- Threshold form of the uniform subcubic bound: `n₀(ε) = exp (exp (c/ε))`. -/
theorem effective_subcubic :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ n : ℕ, huge c ε ≤ n →
      ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
        A.Synchronizing → (A.resetThreshold : ℝ) ≤ ε * (n : ℝ) ^ 3 := by
  obtain ⟨c, hc, hX⟩ := record_exclusion.{u}
  refine ⟨2 * c + 4, by positivity, fun ε hε hε2 n hn ι _ A hs => ?_⟩
  by_contra hlt
  push Not at hlt
  unfold huge at hn
  set x := (2 * c + 4) / ε with hx
  have hx4 : 4 / ε ≤ x := by rw [hx]; gcongr; linarith
  have hex : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hn1 : Real.exp x ≤ n := by linarith [Real.add_one_le_exp (Real.exp x)]
  have hεn : 4 ≤ ε * n := by
    have : 4 / ε ≤ n := hx4.trans (hex.trans hn1)
    rwa [div_le_iff₀ hε, mul_comm] at this
  -- a counterexample at size n gives a strict record at size m with n^2 ≤ m^3
  obtain ⟨m, γ, hγ, C, hnm, hrec, hslow⟩ := record_step A hs hε hεn hlt
  apply hX (ε / 2) (by positivity) (by linarith) m _ γ C hrec hslow
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hlogn : Real.exp x ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hn
  have hmpos : (0 : ℝ) < m := by
    have h1 : (0 : ℝ) < (m : ℝ) ^ 3 := lt_of_lt_of_le (by positivity) hnm
    by_contra h0
    push Not at h0
    have : (m : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg m)
    rw [this] at h1; norm_num at h1
  have hlog3 : 2 * Real.log n ≤ 3 * Real.log m := by
    have := Real.log_le_log (by positivity) hnm
    rwa [Real.log_pow, Real.log_pow] at this
  -- log m ≥ (2/3) exp x ≥ exp (c / (ε/2))
  have hkey : Real.exp (c / (ε / 2)) ≤ Real.log m := by
    have he : Real.exp (c / (ε / 2)) * 2 ≤ Real.exp x := by
      have : x = c / (ε / 2) + 4 / ε := by rw [hx]; field_simp
      rw [this, Real.exp_add]
      have h4 : (2 : ℝ) ≤ Real.exp (4 / ε) := by
        have : (4 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
        linarith [Real.add_one_le_exp (4 / ε)]
      gcongr
    nlinarith [Real.exp_pos (c / (ε / 2))]
  unfold huge
  calc Real.exp (Real.exp (c / (ε / 2))) ≤ Real.exp (Real.log m) := Real.exp_le_exp.mpr hkey
    _ = m := Real.exp_log hmpos

/-- **Main theorem.** An explicit rate `C n^3 / log log n` for the reset threshold. -/
theorem rate :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
      A.Synchronizing →
        (A.resetThreshold : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log (Real.log n) := by
  obtain ⟨c, hc, h⟩ := effective_subcubic.{u}
  refine ⟨2 * c, by positivity, fun n hn ι _ A hs => ?_⟩
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt hnpos]
    -- exp 1 = exp (1/8) ^ 8 < (8/7) ^ 8 < 3
    have h8 : Real.exp (1 / 8) < 1 / (1 - 1 / 8) :=
      Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    have he : Real.exp 1 = Real.exp (1 / 8) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    have : Real.exp 1 < 3 := by
      rw [he]
      calc Real.exp (1 / 8) ^ 8 < (1 / (1 - 1 / 8)) ^ 8 :=
            pow_lt_pow_left₀ h8 (Real.exp_pos _).le (by norm_num)
        _ < 3 := by norm_num
    linarith
  have hL : 0 < Real.log (Real.log n) := Real.log_pos hlog1
  set L := Real.log (Real.log n) with hLdef
  have hcube : (A.resetThreshold : ℝ) ≤ (n : ℝ) ^ 3 := by
    exact_mod_cast A.resetThreshold_le_cube hs
  rcases le_or_gt (2 * c) L with hbig | hsmall
  · -- ε = c / log log n is admissible and n = huge c ε
    have hε : 0 < c / L := by positivity
    have hε2 : c / L ≤ 1 / 2 := by
      rw [div_le_iff₀ hL]; linarith
    have hsize : huge c (c / L) ≤ n := by
      unfold huge
      rw [show c / (c / L) = L by field_simp, hLdef,
        Real.exp_log (by linarith), Real.exp_log hnpos]
    have := h (c / L) hε hε2 n hsize ι A hs
    calc (A.resetThreshold : ℝ) ≤ c / L * (n : ℝ) ^ 3 := this
      _ ≤ 2 * c * (n : ℝ) ^ 3 / L := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hL.le
        nlinarith [pow_pos hnpos 3]
  · -- small sizes: the cubic bound
    calc (A.resetThreshold : ℝ) ≤ (n : ℝ) ^ 3 := hcube
      _ ≤ 2 * c * (n : ℝ) ^ 3 / L := by
        rw [le_div_iff₀ hL]
        nlinarith [pow_pos hnpos 3]

end Cerny.Effective
