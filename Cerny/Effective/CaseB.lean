module

public import Cerny.Main
public import Cerny.Effective.Gauge
public import Cerny.Effective.A.Phase
public import Cerny.Effective.A.Correction

/-!
# Case B with explicit constants

O'Keefe excludes a flat rank profile by `Cerny.pricedExclusion`, built from
`Cerny.phaseBound` (Parts 2–4) and `Cerny.correctionBound` (Parts 5–8). Both are uniform
statements `∀ α β, ∃ η, ∃ n₀`, so their constants cannot be read off the statements. The
explicit versions below fix the shape of the constants:

* the exponent is `expo K α * expo K β = exp (-K/α - K/β)`, from the private-state descent
  `DFA.PriceMinimizer.select` with the schedule `4096^j`;
* the size threshold is `big K η = exp ((K/η)^K)`.

`DFA.small_price_at_flat_budgets` is finite with visible constants and is used
directly. Together they give `flat_drop`, the finite form of Cor 9.2: at every large size the
minimal rank drops by `ζ n / 128` between the lengths `n^{2+δ}` and `n^{3-δ/2}`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

/-- Explicit form of `Cerny.PhaseBound` (Case B Parts 2–4): a priced minimizer of linear
rank and subpower cost forces few short transformations at an exponent `θ` that is at
least a descent loss. -/
theorem phase_bound_explicit :
    ∃ K : ℕ, 0 < K ∧ ∀ α β : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
      ∀ η : ℝ, 0 < η → η ≤ expo K α * expo K β →
        ∀ n : ℕ, big K η ≤ n → ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P : ℝ)
          (w : List ι), A.PhaseInput α β η P w →
            ∃ θ, expo K α * expo K β ≤ θ ∧ θ < 1 / 100000 ∧ A.LowGrowthAt θ := by
  exact ⟨72, by norm_num, phase_bound_at.{u}⟩

/-- Explicit form of `Cerny.CorrectionBound` (Case B Parts 5–8): few short transformations
at an exponent `θ ≥ θmin` contradict a priced minimizer, for every `η` below a polynomial
in `α β θmin`. -/
theorem correction_bound_explicit :
    ∃ K : ℕ, 0 < K ∧ ∀ α β θmin : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → 0 < θmin → θmin ≤ 1 →
      ∀ η : ℝ, 0 < η → η ≤ (α * β * θmin / K) ^ K →
        ∀ n : ℕ, big K η ≤ n → ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P : ℝ)
          (w : List ι), A.PhaseInput α β η P w →
            ∀ θ, θmin ≤ θ → θ < 1 / 100000 → A.LowGrowthAt θ → False := by
  obtain ⟨KF, hKF, hF⟩ := fans_explicit.{u}
  exact ⟨64 * KF + 64, by omega, correction_bound_at hKF hF⟩

/-- Explicit form of `Cerny.PricedExclusion`. -/
theorem priced_exclusion_explicit :
    ∃ K : ℕ, 0 < K ∧ ∀ α β : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
      ∀ n : ℕ, big K (expo K α * expo K β) ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
          ∀ (P : ℝ) (w : List ι), 1 ≤ P → A.PriceMinimizer (P / (n : ℝ) ^ 2) w →
            α * (n : ℝ) ≤ (A.rank w : ℝ) →
            (n : ℝ) ^ (expo K α * expo K β) < P ∨
              (n : ℝ) ^ (expo K α * expo K β) < 1 + P * w.length / (n : ℝ) ^ 2 := by
  obtain ⟨K₁, hK₁, hphase⟩ := phase_bound_explicit.{u}
  obtain ⟨K₂, hK₂, hcorr⟩ := correction_bound_explicit.{u}
  have hKK₁ : K₁ ≤ K₂ * (K₁ + K₂ + 1) := by nlinarith
  have hKK₂ : K₂ ≤ K₂ * (K₁ + K₂ + 1) := by nlinarith
  refine ⟨K₂ * (K₁ + K₂ + 1), by positivity, ?_⟩
  intro α β hα hα1 hβ hβ1 n hn ι _ A hsc hsy hcl P w hP hopt hdense
  set K := K₂ * (K₁ + K₂ + 1)
  -- one exponent η serves both halves: it is below the phase bound and below the
  -- polynomial bound of the correction half (a polynomial of a descent loss)
  set η := expo K α * expo K β with hη
  have hη0 : 0 < η := mul_pos (expo_pos _ _) (expo_pos _ _)
  have hη1 : η ≤ 1 := by
    have := expo_le_one (K := K) hα; have := expo_le_one (K := K) hβ
    have := expo_pos K α; have := expo_pos K β; nlinarith
  set θmin := expo K₁ α * expo K₁ β with hθ
  have hθ0 : 0 < θmin := mul_pos (expo_pos _ _) (expo_pos _ _)
  have hθ1 : θmin ≤ 1 := by
    have := expo_le_one (K := K₁) hα; have := expo_le_one (K := K₁) hβ
    have := expo_pos K₁ α; have := expo_pos K₁ β; nlinarith
  have hηθ : η ≤ θmin :=
    mul_le_mul (expo_anti hKK₁ hα) (expo_anti hKK₁ hβ) (expo_pos _ _).le (expo_pos _ _).le
  have hn₁ : big K₁ η ≤ n := (big_le_big hK₁ hKK₁ hη0 le_rfl hη1).trans hn
  have hn₂ : big K₂ η ≤ n := (big_le_big hK₂ hKK₂ hη0 le_rfl hη1).trans hn
  refine or_iff_not_imp_left.mpr fun hp => lt_of_not_ge fun hc => ?_
  have hin : A.PhaseInput α β η P w := ⟨hsc, hsy, hcl, hP, hopt, hdense, le_of_not_gt hp, hc⟩
  obtain ⟨θ, hθθ, hθs, hg⟩ := hphase α β hα hα1 hβ hβ1 η hη0 hηθ n hn₁ ι A P w hin
  exact hcorr α β θmin hα hα1 hβ hβ1 hθ0 hθ1 η hη0 (poly_expo_le hK₂ hα hα1 hβ) n hn₂ ι A P w hin
    θ hθθ hθs hg

theorem expo_le_frac {K : ℕ} (hK : 8 ≤ K) {ζ : ℝ} (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) :
    expo K ζ ≤ ζ / 80 := by
  unfold expo
  set t := 1 / ζ with ht
  have ht4 : 4 ≤ t := by rw [ht, le_div_iff₀ hζ]; linarith
  have hK8 : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : 8 * t ≤ (K : ℝ) / ζ := by
    rw [ht, mul_one_div]; exact div_le_div_of_nonneg_right hK8 hζ.le
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 8 * t)
  have h2 : 80 * t ≤ Real.exp (8 * t) := by nlinarith
  have hζt : ζ = 1 / t := by rw [ht, one_div_one_div]
  calc Real.exp (-((K : ℝ) / ζ)) ≤ Real.exp (-(8 * t)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / Real.exp (8 * t) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / (80 * t) := by gcongr
    _ = ζ / 80 := by rw [hζt]; field_simp

/-- There is a doubling chain `2^i ≤ n^δ`, `n ≤ 2^(2^i)` once `6 log n < n^δ`. -/
theorem exists_double {n : ℕ} {δ : ℝ} (hn : 3 ≤ n) (h : 6 * Real.log n < (n : ℝ) ^ δ) :
    ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ δ ∧ n ≤ 2 ^ 2 ^ i := by
  set j := Nat.log 2 n + 1 with hj
  refine ⟨Nat.log 2 j + 1, ?_, ?_⟩
  · have hj0 : j ≠ 0 := by omega
    have h2 : 2 ^ (Nat.log 2 j + 1) ≤ 2 * j := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hj0)
    have hlog : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
      have hp : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have := Real.log_le_log (by positivity) hp
      rw [Real.log_pow] at this
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
        norm_num at this ⊢; linarith
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))]
    have hn1 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h8 : Real.exp (1 / 8) < 1 / (1 - 1 / 8) :=
        Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
      have he : Real.exp 1 = Real.exp (1 / 8) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      have : Real.exp 1 < 3 := by
        rw [he]
        calc Real.exp (1 / 8) ^ 8 < (1 / (1 - 1 / 8)) ^ 8 :=
              pow_lt_pow_left₀ h8 (Real.exp_pos _).le (by norm_num)
          _ < 3 := by norm_num
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc (2 : ℝ) ^ (Nat.log 2 j + 1) ≤ 2 * (j : ℝ) := by exact_mod_cast h2
      _ = 2 * ((Nat.log 2 n : ℝ) + 1) := by rw [hj]; push_cast; ring
      _ ≤ 6 * Real.log n := by linarith
      _ ≤ (n : ℝ) ^ δ := h.le
  · have h1 : n < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
    exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2.le)

/-- Finite Cor 9.2: at every large size a strict record has a definite rank drop between
the lengths `n^{2+δ}` and `n^{3-δ/2}`, with `δ = expo K ζ`. The size threshold uses the
smaller scale `expo (2K) ζ = δ^2`. -/
theorem flat_drop :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → ∀ n : ℕ, big K (expo (2 * K) ζ) ≤ n →
      ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
        A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ζ / 128 < A.rankR ⌊(n : ℝ) ^ (2 + expo K ζ)⌋₊ / n -
            A.rankR ⌊(n : ℝ) ^ (3 - expo K ζ / 2)⌋₊ / n := by
  obtain ⟨K₀, hK₀, hpe⟩ := priced_exclusion_explicit.{u}
  refine ⟨2 * K₀ + 8, by positivity, ?_⟩
  intro ζ hζ hζ4 n hn ι _ A hrec hslow
  set K := 2 * K₀ + 8 with hK
  set δ := expo K ζ with hδ
  set η := expo K₀ ζ * expo K₀ ζ with hη
  have hζ1 : ζ ≤ 1 := by linarith
  have hδ0 : 0 < δ := expo_pos _ _
  have hδ4 : δ ≤ 1 / 4 := expo_le_quarter (by positivity) hζ hζ4
  have hδζ : δ ≤ ζ / 80 := expo_le_frac (by omega) hζ hζ4
  have hη0 : 0 < η := mul_pos (expo_pos _ _) (expo_pos _ _)
  have hη1 : η ≤ 1 := by
    have := expo_le_one (K := K₀) hζ; have := expo_pos K₀ ζ; nlinarith
  -- the margin: 4 δ ≤ η, since δ = η · expo 8 ζ
  have h4δ : 4 * δ ≤ η := by
    have e : δ = η * expo 8 ζ := by
      rw [hδ, hη, expo_mul, expo_mul, hK]; congr 1; ring
    rw [e]
    nlinarith [expo_le_quarter (K := 8) (by norm_num) hζ hζ4, expo_pos 8 ζ]
  -- every threshold below comes from big K (δ^2) ≤ n
  have hss : expo (2 * K) ζ = δ * δ := by rw [hδ, expo_mul, two_mul]
  rw [hss] at hn
  have hδδ : 0 < δ * δ := mul_pos hδ0 hδ0
  have hbig : ∀ s', δ * δ ≤ s' → s' ≤ 1 → big 2 s' ≤ n := fun s' h1 h2 =>
    (big_le_big (by norm_num) (by omega) hδδ h1 h2).trans hn
  have hδsq : δ * δ ≤ δ := by nlinarith
  have hδ80 : δ ≤ 1 / 320 := by linarith
  have hn4 : 4 / ζ ≤ (n : ℝ) := by
    have e : 1 / (4 / ζ) = ζ / 4 := by field_simp
    have := le_rpow_of_big (K := 2) le_rfl (β := 1) one_pos le_rfl
      (L := 4 / ζ) (by rw [le_div_iff₀ hζ]; linarith)
      (hbig _ (by rw [e]; nlinarith) (by rw [e]; linarith))
    simpa using this
  have hn3 : 3 ≤ n := by
    have : (16 : ℝ) ≤ 4 / ζ := by rw [le_div_iff₀ hζ]; linarith
    exact_mod_cast (show (3 : ℝ) ≤ n by linarith)
  have hn2 : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hζn : 1 ≤ ζ * n := by
    have := (div_le_iff₀ hζ).mp hn4; linarith
  have h40 : 40 ≤ (n : ℝ) ^ (δ / 2) := by
    have e : δ / 2 / 40 = δ / 80 := by ring
    exact le_rpow_of_big le_rfl (by positivity) (by linarith) (by norm_num)
      (hbig _ (by rw [e]; nlinarith) (by rw [e]; linarith))
  have h2ζ : 2 ≤ ζ * (n : ℝ) ^ (δ / 2) := by
    have e : δ / 2 / (2 / ζ) = δ * ζ / 4 := by field_simp; ring
    have h := le_rpow_of_big (K := 2) le_rfl (β := δ / 2) (by positivity) (by linarith)
      (L := 2 / ζ) (by rw [le_div_iff₀ hζ]; linarith)
      (hbig _ (by rw [e]; nlinarith) (by rw [e]; nlinarith))
    rw [div_le_iff₀ hζ] at h
    linarith
  have hlog : 6 * Real.log n < (n : ℝ) ^ δ :=
    log_lt_rpow_of_big le_rfl hδ0 (by linarith) (by norm_num)
      (hbig _ (by rw [le_div_iff₀ (by norm_num)]; nlinarith) (by
        rw [div_le_one (by norm_num)]; linarith))
  have hpn : big K₀ η ≤ n :=
    (big_le_big hK₀ (by omega) hδδ (hδsq.trans (by linarith)) hη1).trans hn
  by_contra hflat
  push Not at hflat
  obtain ⟨P, w, hP, hopt, hrank, hPle, hcost⟩ :=
    A.small_price_at_flat_budgets hrec.connected hrec.sync hslow hn2 hδ0 hδ4 h4δ h40 h2ζ
      (exists_double hn3 hlog) hflat
  rcases hpe ζ ζ hζ hζ1 hζ hζ1 n hpn ι A hrec.connected hrec.sync
    (hrec.largeCongruences hζ hζn) P w hP hopt hrank with h | h
  · linarith
  · linarith

end Cerny.Effective
