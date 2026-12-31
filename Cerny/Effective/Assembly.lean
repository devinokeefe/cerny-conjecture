module

public import Cerny.Main
public import Cerny.Effective.Gauge
public import Cerny.Effective.CaseA
public import Cerny.Effective.C2.EarlyLoss
public import Cerny.Effective.Vendor.C.PhaseModelWindow
public import Cerny.Effective.Vendor.C.RecordsModelLarge

/-!
# Case A at one size: transfer, preparation and the final contradiction

The last step of `Cerny.Model.exclude` is already a statement about one automaton: it
applies `Cerny.Model.Margins.close` to a `Cerny.Model.Frame` built from the ordered count,
the early loss, a prepared row space (`Cerny.Model.Prepared`), an insertion window and the
cover cost. Its `∀ᶠ` inputs (`Cerny.Four.ScaledTransfer`, `Cerny.Model.window`,
`Cerny.Model.margins`, `Cerny.Model.cover_cost`) are replaced by explicit thresholds here.

The finite cores `Cerny.Four.transfer`, `Cerny.Model.insertion`, `Cerny.Model.bound`,
`Cerny.Model.prepare_finite` and `Cerny.Model.Margins.close` are used directly.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

/-- `Cerny.Four.ScaledTransfer` at one size, with its four size conditions explicit. -/
theorem scaled_transfer_explicit {ζ α : ℝ} (hζ : 0 < ζ) (hu : 100 * ζ ≤ 1) (hα : 0 < α)
    {n : ℕ} (hn : 2 ≤ (n : ℝ)) (hb : 2 ≤ (n : ℝ) ^ ζ) (hm : 400 / α ≤ (n : ℝ) ^ (2 * ζ))
    (hl : 4 * Real.log n < (n : ℝ) ^ ζ) {ι : Type u} {A : DFA ι (Fin n)} {B d t h : ℕ}
    {a b : List ι} {G : Stat.Draw ι} {ρ : ℝ}
    (hr : Rowan.Route A (A.fullImage a) G B d ρ) (hd : α * (n : ℝ) ≤ A.rank b)
    (hdd : (d : ℝ) ≤ (n : ℝ) ^ (1 - 40 * ζ)) (hρ : ρ * n ≤ 1)
    (hp : Short.PairChoice A b (n ^ 2) (powerBudget n (1 + ζ / 2)))
    (ht : B + t + a.length + powerBudget n (2 - 6 * ζ) ≤ h)
    (hc : Real.log ((A.orderedReturns b h).card : ℝ) ≤ (n : ℝ) ^ (1 - 40 * ζ))
    (hloss : ∀ v : List ι, v.length ≤ h →
      (((A.rank b - (A.act (A.fullImage b) (v ++ b)).card : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - 40 * ζ)))
    (hfast : ∀ v : List ι, v.length ≤ powerBudget n (2 - 6 * ζ) →
      (((A.rank a - (A.act (A.fullImage a) v).card : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - 4 * ζ))) :
    Real.log ((A.orderedReturns a t).card : ℝ) ≤ (n : ℝ) ^ (1 - ζ) := by
  have h1 : (1 : ℝ) ≤ n := by linarith
  -- every budget with exponent at least ζ is at least half of its power
  have half : ∀ p : ℝ, ζ ≤ p → (n : ℝ) ^ p ≤ 2 * (powerBudget n p : ℝ) := fun p hp =>
    Four.floor_half (hb.trans (Real.rpow_le_rpow_of_exponent_le h1 hp))
  have hC : 0 < powerBudget n (4 * ζ) := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow h1 (by positivity : (0 : ℝ) ≤ 4 * ζ)
  obtain ⟨hkL, hTn, hkn⟩ := Four.stop_budget h1 hζ
  have hfee := Four.fee_power (d := d) (ρ := ρ) h1 hu hdd hρ
  -- rounds k = n^{1-7ζ}, cutoff C = n^{4ζ}, patterns r = n^{1-2ζ}
  have hgap := Four.gap_power (C := powerBudget n (4 * ζ)) (k := powerBudget n (1 - 7 * ζ))
    (r := powerBudget n (1 - 2 * ζ)) h1 hζ hα hm (half _ (by linarith)) (half _ (by linarith))
    (powerBudget_le _) (half _ (by linarith)) hfee
  have hT := Four.transfer (T := powerBudget n (2 - 6 * ζ)) hr hα hd (Nat.cast_pos.mpr hC)
    (hkn.trans (Nat.le_mul_of_pos_right n hC)) hp (hkL.trans hTn) hkL ht hc hloss hfast hgap
  exact hT.trans (Four.pattern_log hn hl.le)

/-- Pair choices at one size (`pair_choice_core`; `Cerny.Short.eventual_pair`): for
every word `b` of length at most `n^{3-s}`. The protected target is the image of a
price-`(4/ζ)/n²` minimizer. -/
theorem pair_choice_at :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ s σ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < s → s ≤ ζ → s ≤ σ →
      ∀ n : ℕ, big K s ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ∀ b : List ι, (b.length : ℝ) ≤ (n : ℝ) ^ (3 - s) →
            Short.PairChoice A b (n ^ 2) (powerBudget n (1 + σ)) :=
  B.pair_choice_core.{u}

/-- A slow automaton keeps linear rank under every word of length at most `ζ n^3 / 2`. -/
theorem rank_floor {ι : Type u} {n : ℕ} (A : DFA ι (Fin n)) (hs : A.Synchronizing) {ζ : ℝ}
    (_hζ : 0 < ζ) (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (w : List ι)
    (hw : (w.length : ℝ) ≤ ζ * (n : ℝ) ^ 3 / 2) : ζ * (n : ℝ) ≤ A.rank w := by
  have h1 := A.resetThreshold_minRank_real hs w.length
  have h2 : (A.minRank w.length : ℝ) ≤ A.rank w := by exact_mod_cast A.minRank_le le_rfl
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h3 : ζ * (n : ℝ) * (n : ℝ) ^ 2 ≤ A.rank w * (n : ℝ) ^ 2 := by
    have : (A.minRank w.length : ℝ) * (n : ℝ) ^ 2 ≤ A.rank w * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hn2.le
    nlinarith
  exact le_of_mul_le_mul_right h3 hn2

/-- The early loss on the chart below `n^2` at one size (`Cerny.Four.early_loss`), for
`ξ/1500 ≤ ζ' ≤ ξ/40`. The lower end places `2 - ζ'/2` inside the window of `CoarseBelowTwo`
(`C2.early_size_at`); the upper end is the hypothesis of `Four.pre_bounds`. -/
theorem early_loss_at :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ' x ξ τ tol : ℝ, 0 < ζ' → 40 * ζ' ≤ ξ → ξ ≤ 1500 * ζ' → ξ ≤ 1 / 4 →
      ∀ n : ℕ, big K ζ' ≤ n →
        ∀ (ι : Type u) (A : DFA ι (Fin n)) (f : FirstAt A x ξ τ tol), CoarseBelowTwo A f.a ξ →
          ∀ v : List ι, v.length ≤ powerBudget n (2 - 6 * ζ') →
            (((A.rank f.a - (A.act (A.fullImage f.a) v).card : ℕ) : ℝ) ≤
              (n : ℝ) ^ (1 - 4 * ζ')) := by
  refine ⟨320, by norm_num, fun ζ' x ξ τ tol hζ hξ hξ' hξ4 n hn ι A f hc v hv => ?_⟩
  have hζ1 : ζ' ≤ 1 := by linarith
  have hb : big 2 ((ζ' / 2) / 80) ≤ n := by
    have e : ζ' / 2 / 80 = ζ' / ((160 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    exact (big_div_le (K := 2) (m := 160) (by norm_num) (by norm_num) hζ hζ1).trans hn
  have hg : 80 ≤ (n : ℝ) ^ (ζ' / 2) :=
    le_rpow_of_big le_rfl (by linarith) (by linarith) (by norm_num) hb
  have hn1 : 1 ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [Nat.cast_zero, Real.zero_rpow (by linarith)] at hg
      linarith
    · exact_mod_cast h
  have hs := C2.early_size_at (ζ' := ζ') hn1 f hc (by linarith) (by linarith) (by linarith)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Four.pre_bounds hn1 hζ hξ f.room f.short f.deficit
    f.route.nonneg f.mix
  obtain ⟨hf, he, hk⟩ := Four.replay_fits (A := A) hn1 hζ (by linarith) hg h₁ h₂ h₃ h₄
    f.route.nonneg hv
  exact Model.loss_by_replay f.route _ hs hf he hk

/-- The ordered count on the chart below `n^2` at one size (`Cerny.Four.ordered`): the
transfer from a dense chart word `b` with few cheap returns at `n^p`. -/
theorem ordered_at :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ s ζ' x ξ τ tol p γ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < s → s ≤ ζ →
      2 * s ≤ ζ' → 40 * ζ' ≤ ξ → ξ ≤ 1500 * ζ' → ξ ≤ 1 / 4 → 40 * ζ' ≤ γ → 2 + s ≤ p →
      ∀ n : ℕ, big K s ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ∀ b : List ι, (b.length : ℝ) ≤ (n : ℝ) ^ (3 - s) → ζ * (n : ℝ) ≤ A.rank b →
          SmallAt A b p γ →
          ∀ f : FirstAt A x ξ τ tol, CoarseBelowTwo A f.a ξ →
            Real.log ((A.orderedReturns f.a (n ^ 2)).card : ℝ) ≤ (n : ℝ) ^ (1 - ζ') := by
  obtain ⟨KP, hKP, hP⟩ := pair_choice_at.{u}
  obtain ⟨KE, hKE, hE⟩ := early_loss_at.{u}
  refine ⟨KP + KE + 400, by omega, fun ζ s ζ' x ξ τ tol p γ hζ hζ4 hs hsζ hsζ' hξ hξ' hξ4 hγ hp
    n hn ι _ A hrec ht b hb hdb hsmall f hco => ?_⟩
  generalize hKdef : KP + KE + 400 = K at hn
  have hs1 : s ≤ 1 := by linarith
  have hζ'0 : 0 < ζ' := by linarith
  have hζ'1 : ζ' ≤ 1 := by linarith
  have hu : 100 * ζ' ≤ 1 := by linarith
  have hK : ∀ K', 1 ≤ K' → K' ≤ K → big K' s ≤ n := fun K' h1 h2 =>
    (big_le_big h1 h2 hs le_rfl hs1).trans hn
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_exp (by positivity)) hn
  have hK400 : (400 : ℝ) ≤ K := by
    have h0 : (0 : ℝ) ≤ KP + KE := by positivity
    rw [← hKdef]; push_cast; linarith
  have hK3 : (400 : ℝ) ≤ (K : ℝ) ^ 3 := hK400.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hlogle : ∀ L : ℝ, 0 < L → Real.log L ≤ L := fun L hL =>
    (Real.log_le_sub_one_of_pos hL).trans (by linarith)
  have up : ∀ β L : ℝ, s ≤ β → 1 ≤ L → L ≤ 400 / s → L ≤ (n : ℝ) ^ β := by
    intro β L hβ h1 h2
    refine C2.pow_ge_of_big_exp (K := K) (C := 400) (by exact_mod_cast (show 3 ≤ K by
      have : (3 : ℝ) ≤ K := by linarith
      exact_mod_cast this)) hK3 hs hs1 hβ h1 ?_ hn
    have : 400 / s ≤ 400 / s ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith [hlogle L (by linarith)]
  have h400 : (400 : ℝ) ≤ 400 / s := by rw [le_div_iff₀ hs]; linarith
  have h4s : 4 ≤ (n : ℝ) ^ s := up s 4 le_rfl (by norm_num) (by linarith)
  have hns : (n : ℝ) ^ s ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 hs1
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hb2 : 2 ≤ (n : ℝ) ^ ζ' := up ζ' 2 (by linarith) (by norm_num) (by linarith)
  have hm : 400 / ζ ≤ (n : ℝ) ^ (2 * ζ') := up (2 * ζ') (400 / ζ) (by linarith)
    (by rw [le_div_iff₀ hζ]; linarith) (div_le_div_of_nonneg_left (by norm_num) hs hsζ)
  have hl : 4 * Real.log n < (n : ℝ) ^ ζ' := by
    apply log_lt_rpow_of_big (K := 2) le_rfl hζ'0 hζ'1 (by norm_num)
    have e : s / 4 = s / ((4 : ℕ) : ℝ) := by norm_num
    refine (big_le_big (K := 2) (K' := 2) (s := ζ' / 4) (s' := s / 4) (by norm_num) le_rfl
      (by positivity) (by linarith) (by linarith)).trans ?_
    rw [e]
    exact (big_div_le (K := 2) (m := 4) (by norm_num) (by norm_num) hs hs1).trans
      (hK 8 (by norm_num) (by
        have : (8 : ℝ) ≤ K := by linarith
        exact_mod_cast this))
  obtain ⟨hB, ha, hd, hρ⟩ := Four.pre_bounds hn1 hζ'0 hξ f.room f.short f.deficit
    f.route.nonneg f.mix
  have hpair := hP ζ s (ζ' / 2) hζ hζ4 hs hsζ (by linarith) n
    (hK KP hKP (by omega)) ι A hrec ht b hb
  have hfast := fun v hv => hE ζ' x ξ τ tol hζ'0 hξ hξ' hξ4 n
    ((big_le_big hKE le_rfl hs (by linarith) hζ'1).trans (hK KE hKE (by omega))) ι A f hco v hv
  -- the budget `h = ⌊n^p⌋` holds the route, the target, the chart word and the fast range
  have hsq : ∀ q : ℝ, q ≤ 2 → powerBudget n q ≤ n ^ 2 := by
    intro q hq
    have h1 : (powerBudget n q : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      (powerBudget_le _).trans (Real.rpow_le_rpow_of_exponent_le hn1 hq)
    rw [Real.rpow_two] at h1
    exact_mod_cast h1
  have h4 : 4 * n ^ 2 ≤ powerBudget n p := by
    apply Nat.le_floor
    have h1 : (n : ℝ) ^ (2 + s) ≤ (n : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hn1 hp
    rw [Real.rpow_add (by linarith), Real.rpow_two] at h1
    push_cast
    nlinarith
  have hpb := hsq (2 - 6 * ζ') (by linarith)
  have ht' : f.B + n ^ 2 + f.a.length + powerBudget n (2 - 6 * ζ') ≤ powerBudget n p := by
    omega
  have hmono : (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) ^ (1 - 40 * ζ') :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact scaled_transfer_explicit hζ'0 hu hζ hn2 hb2 hm hl f.route hdb hd hρ hpair ht'
    (hsmall.count.trans hmono) (fun v hv => (hsmall.loss v hv).trans hmono) hfast

/-- The prepared row space at one size (`Cerny.Model.prepared`). -/
theorem prepared_at :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ' x ξ τ tol α : ℝ, 0 < ζ' → 40 * ζ' ≤ ξ → ξ ≤ 1 / 4 →
      0 < α → α ≤ 1 →
      ∀ n : ℕ, big K (ζ' * α) ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (f : FirstAt A x ξ τ tol) (D : List ι),
          (((A.fullImage f.a \ Rowan.possible (A.fullImage f.a) (Rowan.Null A D)).card : ℝ) ≤
            2 * ((A.fullImage f.a).card * f.ρ + 4 * f.d)) →
          α * (n : ℝ) ≤ (A.act (A.fullImage f.a) D).card →
            ∃ (C : ℝ) (J : List ι) (V : Submodule ℚ (Fin n → ℚ)), 1 ≤ C ∧
              C ≤ K / (ζ' * α) ∧
              Model.Prepared A (A.fullImage f.a) (f.a ++ J) V D (powerBudget n (1 - 4 * ζ')) C α ζ' := by
  refine ⟨500, by norm_num, fun ζ' x ξ τ tol α hζ hξ hξ4 hα hα1 n hn ι _ A f D hl hlive => ?_⟩
  have hζ1 : ζ' ≤ 1 / 160 := by linarith
  have hs0 : 0 < ζ' * α := by positivity
  have hsζ : ζ' * α ≤ ζ' := by nlinarith
  have hs1 : ζ' * α ≤ 1 := by linarith
  -- the round count `t > 1/(4ζ')` and the constant `C = max 1 (1000(t+1)/α)`
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ, t = ⌊1 / (4 * ζ')⌋₊ + 1 := ⟨_, rfl⟩
  have ht1 : 1 / (4 * ζ') < t := by rw [ht_def]; push_cast; exact Nat.lt_floor_add_one _
  have ht2 : (t : ℝ) ≤ 1 / (4 * ζ') + 1 := by
    rw [ht_def]; push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ 1 / (4 * ζ') by positivity)]
  have h40 : (40 : ℝ) ≤ 1 / (4 * ζ') := by rw [le_div_iff₀ (by positivity)]; linarith
  have htt : (t : ℝ) + 1 ≤ 1 / (2 * ζ') := by
    have : 1 / (2 * ζ') = 2 * (1 / (4 * ζ')) := by field_simp; ring
    linarith
  have h4t : 1 < 4 * ζ' * t := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ζ')).mp ht1
    linarith
  set C := max 1 (1000 * ((t : ℝ) + 1) / α) with hC
  have hc : 1000 * ((t : ℝ) + 1) ≤ C * α := (div_le_iff₀ hα).mp (le_max_right _ _)
  have hCle : C ≤ ((500 : ℕ) : ℝ) / (ζ' * α) := by
    apply max_le
    · rw [le_div_iff₀ hs0]; push_cast; linarith
    · rw [div_le_div_iff₀ hα hs0]; push_cast
      have h1 := mul_le_mul_of_nonneg_right htt (by positivity : (0 : ℝ) ≤ 1000 * (ζ' * α))
      have e : 1 / (2 * ζ') * (1000 * (ζ' * α)) = 500 * α := by field_simp; ring
      nlinarith
  -- the size conditions, all at exponents at least `ζ' α`
  have up : ∀ β L : ℝ, ζ' * α ≤ β → 1 ≤ L → L ≤ 50 / (ζ' * α) → L ≤ (n : ℝ) ^ β := by
    intro β L hβ h1 h2
    refine C2.pow_ge_of_big_exp (K := 500) (C := 50) (by norm_num) (by norm_num) hs0 hs1 hβ h1
      ?_ hn
    have h3 : 50 / (ζ' * α) ≤ 50 / (ζ' * α) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith [Real.log_le_sub_one_of_pos (show 0 < L by linarith)]
  have h50 : (3 : ℝ) ≤ 50 / (ζ' * α) := by rw [le_div_iff₀ hs0]; linarith
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_exp (by positivity)) hn
  have h3s : 3 ≤ (n : ℝ) ^ (ζ' * α) := up _ 3 le_rfl (by norm_num) h50
  have hn' : (1 : ℝ) < n := by
    have : (n : ℝ) ^ (ζ' * α) ≤ n := by simpa using Real.rpow_le_rpow_of_exponent_le hn1 hs1
    linarith
  have hiα : 1 / (2 * ζ') ≤ 50 / (ζ' * α) := by
    rw [div_le_div_iff₀ (by positivity) hs0]; nlinarith
  have h₁ : 3 ≤ (n : ℝ) ^ (ξ - 6 * ζ') := up _ 3 (by linarith) (by norm_num) h50
  have h₂ : 2 ≤ (n : ℝ) ^ (2 * ζ') := up _ 2 (by linarith) (by norm_num) (by linarith)
  have h₃ : 100 * ((t : ℝ) + 1) / α ≤ (n : ℝ) ^ (2 * ζ') := by
    apply up _ _ (by linarith)
    · rw [le_div_iff₀ hα]; nlinarith
    · rw [div_le_div_iff₀ hα hs0]
      have := mul_le_mul_of_nonneg_right htt (by positivity : (0 : ℝ) ≤ 100 * (ζ' * α))
      have e : 1 / (2 * ζ') * (100 * (ζ' * α)) = 50 * α := by field_simp; ring
      nlinarith
  have hlen : (t : ℝ) + 1 ≤ (n : ℝ) ^ (10 * ξ - 10 * ζ') :=
    up _ _ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) t]) (htt.trans hiα)
  have hm : (A.fullImage f.a).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hy : α * n ≤ (A.fullImage f.a).card := hlive.trans (Nat.cast_le.mpr (A.card_act_le _ _))
  obtain ⟨hs, hs', he⟩ := Model.prep_numbers (t := t) hn' hm hα hy f.route.nonneg hξ4 hζ hξ
    f.deficit f.mix h4t h₁ h₂ h₃
  obtain ⟨J, V, hP⟩ := Model.prepare_finite f.route hl hs hs'
    (Model.prep_length (t := t) hn1 hζ hξ f.short f.room hlen) hlive hα hc he
  exact ⟨C, J, V, le_max_left _ _, hCle, hP⟩

/-- Explicit form of `Cerny.Model.window` (insertion laws from the ordered count). -/
theorem window_explicit :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ : ℝ, 0 < ζ → 100 * ζ ≤ 1 → ∀ n : ℕ, big K ζ ≤ n →
      ∀ {ι : Type u} {A : DFA ι (Fin n)} {b J : List ι},
        (b ++ J).length ≤ powerBudget n (2 - 10 * ζ) →
        Real.log ((A.orderedReturns b (n ^ 2)).card : ℝ) ≤ (n : ℝ) ^ (1 - 20 * ζ) →
          ∃ L R : Stat.Draw ι,
            (∀ (i : L.Ω) (j : R.Ω), (L.word i).length + 2 * n + (R.word j).length +
              (b ++ J).length ≤ powerBudget n (2 - 6 * ζ)) ∧
            Model.Insertion A (A.fullImage b) (b ++ J) L R (1 / ((n : ℝ) ^ (ζ / 10)) ^ 20) := by
  refine ⟨512, by norm_num, fun ζ hζ hu n hn ι A b J hlen hlog => ?_⟩
  have hζ1 : ζ ≤ 1 := by linarith
  -- the two size conditions of the vendored window_at
  have hp : 256 ≤ (n : ℝ) ^ ζ :=
    le_rpow_of_big le_rfl hζ hζ1 (by norm_num)
      ((big_div_le (K := 2) (m := 256) (by norm_num) (by norm_num) hζ hζ1).trans hn)
  have hn1 : 1 ≤ (n : ℝ) := by
    have hb : big 2 (1 / 1) ≤ n := by
      rw [div_one]
      exact (big_le_big (by norm_num) (by norm_num : 2 ≤ 512) hζ hζ1 le_rfl).trans hn
    have h := le_rpow_of_big (K := 2) le_rfl (β := 1) one_pos le_rfl (L := 1) le_rfl hb
    simpa using h
  exact Cerny.Effective.Model.window_at Model.insertion hζ hu hn1 hp hlen hlog

/-- A power exceeds `L` once `log L ≤ β log n`. -/
theorem le_rpow_of_log_le {L β : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < (n : ℝ))
    (h : Real.log L ≤ β * Real.log n) : L ≤ (n : ℝ) ^ β := by
  rw [Real.rpow_def_of_pos hn, mul_comm]
  calc L = Real.exp (Real.log L) := (Real.exp_log hL).symm
    _ ≤ _ := Real.exp_le_exp.mpr h

/-- Explicit form of `Cerny.Model.margins`. -/
theorem margins_explicit :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ C α ζ : ℝ, 0 < ζ → 100 * ζ ≤ 1 → 1 ≤ C → 0 < α → α ≤ 1 →
      ∃ K r : ℕ, 8 ≤ α * K ∧ (K : ℝ) ≤ K₀ / α ∧ (r : ℝ) ≤ K₀ / ζ ∧
        ∀ n : ℕ, big K₀ (ζ * α / C) ≤ n →
          Model.Margins n (powerBudget n (1 - 4 * ζ)) K r C α (Model.threshold K)
            ((n : ℝ) ^ (ζ / 10)) := by
  refine ⟨20, by norm_num, fun C α ζ hζ hu hC hα hα1 => ?_⟩
  have hζ1 : ζ ≤ 1 / 100 := by linarith
  have hC0 : 0 < C := by linarith
  set K := ⌊8 / α⌋₊ + 1 with hKdef
  set r := ⌊10 / ζ⌋₊ + 1 with hrdef
  have hK1 : 8 / α < K := by rw [hKdef]; push_cast; exact Nat.lt_floor_add_one _
  have hK2 : (K : ℝ) ≤ 8 / α + 1 := by
    rw [hKdef]; push_cast; linarith [Nat.floor_le (show 0 ≤ 8 / α by positivity)]
  have hr1 : 10 / ζ < r := by rw [hrdef]; push_cast; exact Nat.lt_floor_add_one _
  have hr2 : (r : ℝ) ≤ 10 / ζ + 1 := by
    rw [hrdef]; push_cast; linarith [Nat.floor_le (show 0 ≤ 10 / ζ by positivity)]
  have hia : 1 ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
  have hiz : 100 ≤ 1 / ζ := by rw [le_div_iff₀ hζ]; linarith
  have hK9 : (K : ℝ) ≤ 9 / α := by
    have : 8 / α + 1 ≤ 9 / α := by
      rw [div_add_one hα.ne', div_le_div_iff_of_pos_right hα]; linarith
    linarith
  have hr11 : (r : ℝ) ≤ 11 / ζ := by
    have : 10 / ζ + 1 ≤ 11 / ζ := by
      rw [div_add_one hζ.ne', div_le_div_iff_of_pos_right hζ]; linarith
    linarith
  have h920 : 9 / α ≤ 20 / α := by gcongr; norm_num
  have h1120 : 11 / ζ ≤ 20 / ζ := by gcongr; norm_num
  refine ⟨K, r, ?_, by push_cast; linarith, by push_cast; linarith, ?_⟩
  · rw [div_lt_iff₀ hα] at hK1; linarith
  intro n hn
  -- the budget Y = 30 C / (α ζ) bounds the logarithm of every size condition
  set Y := 30 * C / (α * ζ) with hYdef
  have hαζ : 0 < α * ζ := by positivity
  have hαζ1 : α * ζ ≤ 1 / 100 := by nlinarith
  have hY1 : 3000 ≤ Y := by
    rw [hYdef, le_div_iff₀ hαζ]; nlinarith [hαζ1]
  have hYC : 30 * C ≤ Y := by
    rw [hYdef, le_div_iff₀ hαζ]; nlinarith [hαζ1, mul_le_mul_of_nonneg_left hαζ1 hC0.le]
  have hYa : 30 / α ≤ Y := by
    rw [hYdef, div_le_div_iff₀ hα hαζ]; nlinarith [mul_le_mul_of_nonneg_left hζ1 hα.le]
  have hYz : 30 / ζ ≤ Y := by
    rw [hYdef, div_le_div_iff₀ hζ hαζ]; nlinarith [mul_le_mul_of_nonneg_left hα1 hζ.le]
  -- (ζ/10) log n ≥ Y
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hlogn : ((20 : ℕ) / (ζ * α / C) : ℝ) ^ 20 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hn
  set b : ℝ := ((20 : ℕ) : ℝ) / (ζ * α / C) with hb
  have hb' : b = 20 * C / (ζ * α) := by rw [hb]; push_cast; field_simp
  have hb1 : 1 ≤ b := by
    rw [hb', le_div_iff₀ (by positivity)]; nlinarith
  have hb2 : b ^ 2 ≤ b ^ 20 := pow_le_pow_right₀ hb1 (by norm_num)
  have hkey : Y ≤ ζ / 10 * Real.log n := by
    have h1 : ζ / 10 * b ^ 2 = 40 * C ^ 2 / (ζ * α ^ 2) := by rw [hb']; field_simp; ring
    have h2 : Y ≤ 40 * C ^ 2 / (ζ * α ^ 2) := by
      rw [hYdef, div_le_div_iff₀ hαζ (by positivity)]
      have hp : 0 < C * α * ζ := by positivity
      have h30 : 30 * α ≤ 40 * C := by linarith
      calc 30 * C * (ζ * α ^ 2) = (C * α * ζ) * (30 * α) := by ring
        _ ≤ (C * α * ζ) * (40 * C) := mul_le_mul_of_nonneg_left h30 hp.le
        _ = 40 * C ^ 2 * (α * ζ) := by ring
    have h3 : ζ / 10 * b ^ 2 ≤ ζ / 10 * Real.log n :=
      mul_le_mul_of_nonneg_left (hb2.trans hlogn) (by positivity)
    linarith
  have hsize : ∀ L : ℝ, 0 < L → Real.log L ≤ Y → L ≤ (n : ℝ) ^ (ζ / 10) := fun L hL h =>
    le_rpow_of_log_le hL hnpos (h.trans hkey)
  have hlog_le : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx =>
    (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  have hKpos : (0 : ℝ) < K := by positivity
  have h930 : 9 / α ≤ 30 / α := by gcongr; norm_num
  have h1130 : 11 / ζ ≤ 30 / ζ := by gcongr; norm_num
  have hrpos : (0 : ℝ) < r := by positivity
  have hthr : 1 / Model.threshold K = 8 * 2 ^ K := by
    unfold Model.threshold; field_simp; ring
  have hn1 : 1 < (n : ℝ) := by
    have : 0 < Real.log n := by
      have := one_le_pow₀ (n := 2) hb1
      linarith [hb2.trans hlogn]
    exact (Real.log_pos_iff hnpos.le).mp this
  refine Cerny.Effective.Model.margins_at hζ hu hC hα K r (by rw [one_div_div]; linarith) ?_ ?_ ?_ ?_
    ?_ ?_ hn1
  · exact hsize 512 (by norm_num) ((hlog_le 512 (by norm_num)).trans (by linarith))
  · exact hsize C hC0 ((hlog_le C hC0).trans (by linarith))
  · exact hsize K hKpos ((hlog_le K hKpos).trans (by linarith))
  · exact hsize r hrpos ((hlog_le r hrpos).trans (by linarith))
  · exact hsize (1 / α) (by positivity) ((hlog_le _ (by positivity)).trans (by
      have : 1 / α ≤ 30 / α := by gcongr; norm_num
      linarith))
  · rw [hthr]
    apply hsize _ (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h8 := hlog_le 8 (by norm_num)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    have hK2' : (K : ℝ) * Real.log 2 ≤ K := by
      simpa using mul_le_mul_of_nonneg_left h2 hKpos.le
    have h21 : (21 : ℝ) ≤ 21 / α := by rw [le_div_iff₀ hα]; linarith
    have e : 30 / α = 9 / α + 21 / α := by ring
    linarith

/-- Explicit form of `Cerny.Model.cover_cost`. -/
theorem cover_cost_explicit :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ C β : ℝ, 1 ≤ C → 0 < β → β ≤ 1 → ∀ n : ℕ, big K₀ (β / C) ≤ n →
      ∀ t : ℕ, 0 < t → ∃ M : ℕ, (M : ℝ) ≤ 2 * t * (n : ℝ) ^ β ∧
        16 * (n : ℝ) ^ 3 * (1 - 1 / (2 * C * t)) ^ M < 1 := by
  refine ⟨32, by norm_num, fun C β hC hβ hβ1 n hn t ht => ?_⟩
  have hC0 : 0 < C := by linarith
  have hs : 0 < β / C := by positivity
  have hs1 : β / C ≤ 1 := by rw [div_le_one hC0]; linarith
  -- 16 C log n < n^β and n ≥ 16
  have hlog : 16 * C * Real.log n < (n : ℝ) ^ β := by
    have e : β / (16 * C) = β / C / ((16 : ℕ) : ℝ) := by push_cast; field_simp
    apply log_lt_rpow_of_big (K := 2) le_rfl hβ hβ1 (by linarith)
    rw [e]
    exact (big_div_le (K := 2) (m := 16) (by norm_num) (by norm_num) hs hs1).trans hn
  have hn16 : (16 : ℝ) ≤ n := by
    have h := hn
    unfold big at h
    have h32 : (32 : ℝ) ≤ (32 : ℝ) / (β / C) := by
      rw [le_div_iff₀ hs]; nlinarith
    have hp : (32 : ℝ) ≤ ((32 : ℕ) / (β / C) : ℝ) ^ 32 := by
      push_cast
      exact h32.trans (le_self_pow₀ (by linarith) (by norm_num))
    have := Real.add_one_le_exp (((32 : ℕ) / (β / C) : ℝ) ^ 32)
    linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set M := ⌈(t : ℝ) * (n : ℝ) ^ β⌉₊ with hM
  have hm : (t : ℝ) * (n : ℝ) ^ β ≤ M := Nat.le_ceil _
  have hp1 : 1 ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ.le
  refine ⟨M, ?_, ?_⟩
  · have ha : (M : ℝ) < (t : ℝ) * (n : ℝ) ^ β + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hx : 1 ≤ 2 * C * t := by nlinarith
  have hx0 : 0 < 2 * C * t := by linarith
  -- (1 - 1/x)^M ≤ exp (-M/x) ≤ exp (-(n^β)/(2C))
  have hpow : (1 - 1 / (2 * C * t)) ^ M ≤ Real.exp (-((n : ℝ) ^ β / (2 * C))) := by
    calc (1 - 1 / (2 * C * t)) ^ M ≤ (Real.exp (-(1 / (2 * C * t)))) ^ M :=
          pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hx0).mpr hx))
            (by linarith [Real.add_one_le_exp (-(1 / (2 * C * t)))]) _
      _ = Real.exp (-(M / (2 * C * t))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-((n : ℝ) ^ β / (2 * C))) := by
          apply Real.exp_le_exp.mpr
          rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) hx0]
          nlinarith
  have hl16 : Real.log 16 ≤ Real.log n := Real.log_le_log (by norm_num) hn16
  have hl0 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hkey : Real.log 16 + 3 * Real.log n < (n : ℝ) ^ β / (2 * C) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  calc 16 * (n : ℝ) ^ 3 * (1 - 1 / (2 * C * t)) ^ M
      ≤ 16 * (n : ℝ) ^ 3 * Real.exp (-((n : ℝ) ^ β / (2 * C))) := by gcongr
    _ = Real.exp (Real.log 16 + 3 * Real.log n - (n : ℝ) ^ β / (2 * C)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
          show 3 * Real.log n = Real.log ((n : ℝ) ^ 3) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (by positivity)]
    _ < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)

/-- The final contradiction at one size: the per-size step of `Cerny.Model.exclude`. -/
theorem exclude_at :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ C α : ℝ, 0 < ζ → 100 * ζ ≤ 1 → 1 ≤ C → 0 < α → α ≤ 1 →
      ∀ n : ℕ, big K (ζ * α / C) ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (b J D : List ι)
          (V : Submodule ℚ (Fin n → ℚ)),
          A.StronglyConnected → A.Synchronizing →
          Real.log ((A.orderedReturns b (n ^ 2)).card : ℝ) ≤ (n : ℝ) ^ (1 - 20 * ζ) →
          (∀ v : List ι, v.length ≤ powerBudget n (2 - 6 * ζ) →
            (((A.rank b - (A.act (A.fullImage b) v).card : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - 4 * ζ))) →
          Model.Prepared A (A.fullImage b) (b ++ J) V D (powerBudget n (1 - 4 * ζ)) C α ζ →
            False := by
  obtain ⟨K₁, hK₁, hW⟩ := window_explicit.{u}
  obtain ⟨K₀, hK₀, hM⟩ := margins_explicit
  obtain ⟨K₂, hK₂, hC⟩ := cover_cost_explicit
  refine ⟨K₁ + K₀ + 10 * K₂, by omega, fun ζ C α hζ hu hc ha ha1 n hn ι _ A b J D V hcon hsy hlog
    hloss g => ?_⟩
  have hζ1 : ζ ≤ 1 := by linarith
  have hc0 : 0 < C := by linarith
  have hs0 : 0 < ζ * α / C := by positivity
  have hsζ : ζ * α / C ≤ ζ := by
    rw [div_le_iff₀ hc0]; nlinarith
  have hs1 : ζ * α / C ≤ 1 := by linarith
  have hK : ∀ K', 1 ≤ K' → K' ≤ K₁ + K₀ + 10 * K₂ → big K' (ζ * α / C) ≤ n :=
    fun K' h1 h2 => (big_le_big h1 h2 hs0 le_rfl hs1).trans hn
  -- the insertion laws, the margins and the cover length at this size
  obtain ⟨L, R, hroom, hin⟩ := hW ζ hζ hu n
    ((big_le_big hK₁ le_rfl hs0 hsζ hζ1).trans (hK K₁ hK₁ (by omega))) g.length hlog
  obtain ⟨Kt, r, hk, -, -, hmar⟩ := hM C α ζ hζ hu hc ha ha1
  have hmar' := hmar n (hK K₀ hK₀ (by omega))
  have hcov : big K₂ ((ζ / 10) / C) ≤ n := by
    have e : ζ * α / C / ((10 : ℕ) : ℝ) ≤ ζ / 10 / C := by
      push_cast
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left ha1 (by positivity : (0 : ℝ) ≤ ζ * (10 * C))
      nlinarith
    refine (big_le_big hK₂ le_rfl (by positivity) e (by
      rw [div_le_one hc0]; linarith)).trans ?_
    exact (big_div_le (K := K₂) (m := 10) hK₂ (by norm_num) hs0 hs1).trans
      (hK (10 * K₂) (by omega) (by omega))
  obtain ⟨M, hMle, hcover⟩ := hC C (ζ / 10) hc (by positivity) (by linarith) n hcov
    (Module.finrank ℚ V) g.active
  have hf : Model.Frame A (A.fullImage b) (b ++ J) V L R (powerBudget n (2 - 6 * ζ))
      (powerBudget n (1 - 4 * ζ)) C α (1 / ((n : ℝ) ^ (ζ / 10)) ^ 20) :=
    ⟨hcon, hsy, ha, hc, by positivity, g.dense, g.image, hroom,
      fun v hv => Nat.le_floor (hloss v hv), g.active, g.base, g.stable, g.disperse, hin⟩
  exact hmar'.close Model.bound hf g.null g.live hk hMle hcover

end Cerny.Effective
