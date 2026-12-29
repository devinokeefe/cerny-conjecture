module

public import Cerny.FanSparse
public import Cerny.FanLimit
public import Cerny.ChartStart

/-!
# Case B, Part 6.2. Power parameters for the common sparse law

The number of available short commands is controlled by the phase
assumption at the full map budget. The insertion stage count also
works for reverse coding. The density and lower exponent are fixed
before the sparse tolerance and all subsequent cutoffs.
-/

@[expose] public section
noncomputable section

open Filter

namespace Cerny.Fan

open Chart

universe u

variable {n r s K J Z : ℕ} {γ ξ θ θ₀ : ℝ}

theorem branch_gap (hr : 0 < r) (hK : 0 < K)
    (hz : 0 < Z) (hlog : Real.log Z < (J : ℝ))
    (hscale : Real.exp 1 * (r : ℝ) * K ≤ γ * s) :
    (Z : ℝ) * ((r * K : ℕ) : ℝ) ^ J < (γ * s)^J := by
  have he : (Z : ℝ) < (Real.exp 1) ^ J := by
    rw [← Real.exp_nat_mul, mul_one]
    exact (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hz)).mp hlog
  refine (mul_lt_mul_of_pos_right he (by positivity :
    (0 : ℝ) < ((r * K : ℕ) : ℝ) ^ J)).trans_le ?_
  rw [← mul_pow, Nat.cast_mul, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) hscale J

/-- The stage count from insertion also exceeds the log number
of transformations, before use of the power-sized fan. -/
theorem short_stages {ι : Type*} {A : DFA ι (Fin n)}
    (hg : A.LowGrowthAt θ)
    (hn : 2 ≤ (n : ℝ)) (hθ : 0 ≤ θ) (ht : θ ≤ 1 / 100000)
    (hbig : 32 < (n : ℝ) ^ (4 * (θ / 16))) :
    ∃ J : ℕ, J * insertionBudget n θ ≤ mapBudget n θ ∧
      Real.log ((A.shortMaps (mapBudget n θ)).card : ℝ) < J := by
  obtain ⟨i, hi, hu⟩ := Chart.insertion_parameters
    (p := 2 - 20 * θ) hn (by positivity) (by linarith only [ht]) hbig
  rw [show 2 - 20 * θ - 1 - 8 * (θ / 16) = 2 - 20 * θ - 1 - θ / 2 by ring] at hu
  refine ⟨i, hi, (lt_of_le_of_lt hg hu).trans_le ?_⟩
  have hn' : (1 : ℝ) ≤ n := by linarith
  have he : (n : ℝ) ^ (-(θ / 16)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith)
  exact mul_le_of_le_one_right (Nat.cast_nonneg i)
    (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-(θ / 16))])

theorem size_margin (hn : 1 ≤ (n : ℝ))
    (hr : Real.exp 1 * r ≤ (n : ℝ) ^ (ξ / 2)) :
    Real.exp 1 * (r : ℝ) * powerBudget n (ξ / 4) ≤
      (n : ℝ) ^ (-(ξ / 4)) * size n ξ := by
  have hn' := zero_lt_one.trans_le hn
  refine (mul_le_mul hr (Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (ξ / 4)))
    (Nat.cast_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (size_lower n ξ) (by positivity))
  rw [← Real.rpow_add hn', ← Real.rpow_add hn']
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

theorem twice_budget {a p q : ℝ} (hn : 1 ≤ (n : ℝ)) (h : 2 ≤ (n : ℝ)^a)
    (he : a + p ≤ q) : 2 * powerBudget n p ≤ powerBudget n q := by
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_ofNat]
  refine (mul_le_mul h (Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ)^p))
    (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le hn)]
  exact Real.rpow_le_rpow_of_exponent_le hn he

/-- All deterministic bounds on the size parameters. -/
structure SparseScale (n r : ℕ) (θ₀ θ ξ : ℝ) : Prop where
  large : 2 ≤ (n : ℝ)
  floor : θ₀ ≤ θ
  positive : 0 < θ₀
  upper : θ ≤ 1 / 100000
  labels : 1 ≤ powerBudget n (ξ / 4)
  growth : 32 < (n : ℝ) ^ (4 * (θ / 16))
  gain : Real.exp 1 * r ≤ (n : ℝ) ^ (ξ / 2)
  fan_length : n ≤ powerBudget n (1 + θ₀ / 32)
  routes : powerBudget n (1 + θ₀ / 32) + n ≤ insertionBudget n θ
  short : insertionBudget n θ ≤ mapBudget n θ
  mix : mapBudget n θ ≤ mixerBudget n θ
  protection : n + mapBudget n θ ≤ protectionBudget n θ₀

/-- B6.2.12. The required margins hold uniformly over the phase exponent. -/
theorem eventually_scale (r : ℕ) (h₀ : 0 < θ₀) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, θ₀ ≤ θ → θ ≤ 1 / 100000 → SparseScale n r θ₀ θ ξ := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) ^ (ξ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hξ)).comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ (θ₀ / 32)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < θ₀ / 32)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (eventually_ge_atTop (Real.exp 1 * r)),
    hy.eventually (eventually_gt_atTop 32), eventually_ge_atTop 2] with n he hb hn
  intro θ hθ ht
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hbig : (2 : ℝ) ≤ (n : ℝ) ^ (θ₀ / 32) := by linarith
  have hfan : n ≤ powerBudget n (1 + θ₀ / 32) := by
    apply Nat.le_floor
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁
      (by linarith : (1 : ℝ) ≤ 1 + θ₀ / 32)
  have hs : insertionBudget n θ ≤ mapBudget n θ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith))
  have hr : powerBudget n (1 + θ₀ / 32) + n ≤ insertionBudget n θ := by
    have := twice_budget hn₁ hbig (by linarith : θ₀ / 32 + (1 + θ₀ / 32) ≤ 1 + θ / 16)
    unfold insertionBudget
    omega
  refine ⟨hn₂, hθ, h₀, ht, Nat.le_floor ?_, hb.trans_le ?_, he, hfan, hr, hs,
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)), ?_⟩
  · rw [Nat.cast_one]
    exact Real.one_le_rpow hn₁ (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  · have hh : 2 * mapBudget n θ ≤ protectionBudget n θ₀ :=
      twice_budget hn₁ hbig (by linarith)
    omega

/-- B6.2.13. A common sparse mixer at a fixed admissible size. -/
theorem SparseScale.sparse_mixer {ι : Type u} {A : DFA ι (Fin n)}
    {R : Finset (Fin n)} (h : SparseScale n r θ₀ θ ξ)
    (hr : 0 < r) (hc : A.StronglyConnected) (hdense : n ≤ R.card * r)
    (hp : A.Protected R (protectionBudget n θ₀)) (hg : A.LowGrowthAt θ)
    (hfan : ∀ x y, x ≠ y → A.FanAt x y R (size n ξ) (powerBudget n (1 + θ₀ / 32)))
    (hmix : HasMixer A (mixerBudget n θ) ((n : ℝ)^(-12 : ℝ))) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : FiniteLaw Ω) (W : Ω → List ι),
      (∀ i, (W i).length ≤ 2 * mixerBudget n θ) ∧ Mixer A p W ((n : ℝ)^(-12 : ℝ)) ∧
      SparseLaw A p W (powerBudget n (ξ / 4)) ((n : ℝ)^(-(ξ / 4))) := by
  obtain ⟨J, hJ, hlog⟩ := short_stages hg h.large (h.positive.le.trans h.floor) h.upper h.growth
  have hn : 1 ≤ (n : ℝ) := (by norm_num : (1 : ℝ) ≤ 2).trans h.large
  have hz := Finset.card_pos.mpr (A.shortMaps_nonempty (mapBudget n θ))
  have hgap := branch_gap hr h.labels hz hlog (size_margin hn h.gain)
  have hprot : A.Protected R (Fintype.card (Fin n) + J * insertionBudget n θ) := by
    rw [Fintype.card_fin]
    exact hp.mono ((Nat.add_le_add_left hJ n).trans h.protection)
  obtain ⟨d, U, hU, hu⟩ := sparse_law_of_fans hc
    (by simpa only [Fintype.card_fin] using hdense)
    hfan (by simpa only [Fintype.card_fin] using h.routes) hprot hJ
    (fun z => A.mem_shortMaps (f := z)) (by positivity) hgap
  obtain ⟨Λ, hΛ, q, V, hV, hv⟩ := hmix
  refine ⟨Λ × ↥(A.shortMaps (mapBudget n θ)), inferInstance, q.prod d,
    fun i => V i.1 ++ U i.2, ?_, hv.append d U, hu.prepend q V⟩
  intro i
  rw [List.length_append, two_mul]
  exact Nat.add_le_add (hV _) ((hU _).trans h.mix)

end Cerny.Fan
