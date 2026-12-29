module

public import Cerny.Local
public import Cerny.RecordsFlat
public import Cerny.RecordsProfile

/-!
# S2. A simultaneous rank loss on all short full images

This application of the local drop excludes a proposed cap j = 1
directly. One word speeds up the loss on every sufficiently short
full image at once.
-/

public section

open Filter

namespace Cerny.Scale

universe u

variable {n : ℕ} {C h η ρ : ℝ}

theorem cost_margin (hn : 1 ≤ (n:ℝ)) (he : 0 < η) (hr : η < ρ)
    (hu : 3 ≤ (n:ℝ)^(η/2)) (hv : C ≤ (n:ℝ)^(ρ-η)) (hw : 4 ≤ (n:ℝ)^(h-(2+η))) :
    (2 + (n:ℝ)^(-ρ)) * (n:ℝ)^(2+η/2) ≤ (n:ℝ)^(2+η) ∧
    4 * (n:ℝ)^(2+η) ≤ (n:ℝ)^h ∧
    C * (n:ℝ)^(2+η) / (n:ℝ)^2 ≤ (n:ℝ)^ρ := by
  have hp := zero_lt_one.trans_le hn
  have hs : (n:ℝ)^(-ρ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (neg_nonpos.mpr (he.trans hr).le)
  refine ⟨?_, ?_, ?_⟩
  · apply (mul_le_mul_of_nonneg_right
      (show 2 + (n:ℝ)^(-ρ) ≤ (n:ℝ)^(η/2) by linarith only [hu, hs]) (by positivity)).trans_eq
    rw [← Real.rpow_add hp]
    congr 1
    ring
  · apply (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq
    rw [← Real.rpow_add hp, sub_add_cancel]
  · rw [div_le_iff₀ (sq_pos_of_pos hp)]
    apply (mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq
    rw [← Real.rpow_two, ← Real.rpow_add hp, ← Real.rpow_add hp]
    congr 1
    ring

/-- A fixed-cost acceleration on every sufficiently short full image.
The same v is chosen before z. -/
theorem fast_loss {ζ β : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) (hh : 2 < h) (hh' : h < 3)
    (hC : 0 ≤ C) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
      A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
      ζ * (n:ℝ)^3 ≤ A.resetThreshold →
      ∃ v : List ι, 4 * v.length ≤ powerBudget n h ∧
        ∀ z : List ι, z.length ≤ powerBudget n (2+γ) →
          C * v.length / (n:ℝ)^2 < (A.rank z : ℝ) - A.rank (z ++ v) := by
  obtain ⟨ρ, hρ, n₀, hdrop⟩ := Local.drop.{u} ζ β hζ hβ
  obtain ⟨η, hη, hu⟩ := exists_between (lt_min hρ (sub_pos.mpr hh))
  obtain ⟨hg, hh₀⟩ := lt_min_iff.mp hu
  have hlt : 2 + η < h := by linarith only [hh₀]
  have grow (x : ℝ) (hx : 0 < x) (T : ℝ) :
      ∀ᶠ n : ℕ in atTop, T ≤ (n:ℝ)^x :=
    ((tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop T)
  refine ⟨η/2, half_pos hη, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop n₀, grow _ (half_pos hη) 3,
    grow _ (sub_pos.mpr hg) C, grow _ (sub_pos.mpr hlt) 4, grow _ (sub_pos.mpr hh') (2 / ζ)]
    with n hn hn₀ ha hb hc hbound
  intro ι _ A hconn hsync hclasses hreset
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos := zero_lt_one.trans_le hn₁
  obtain ⟨hgap, hhg, hprice⟩ := cost_margin hn₁ hη hg ha hb hc
  have hT : 2 * (powerBudget n (2+η) : ℝ) ≤ ζ * (n:ℝ)^3 := by
    have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ hζ).mp hbound)
      (Real.rpow_nonneg hpos.le h)
    rw [mul_comm _ ζ, mul_assoc ζ, ← Real.rpow_add hpos, sub_add_cancel,
      show (3 : ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hu
    have hf : (powerBudget n (2+η) : ℝ) ≤ (n:ℝ)^(2+η) := Nat.floor_le (by positivity)
    linarith only [hf, hhg, hu, Real.rpow_nonneg hpos.le (2+η)]
  have hrank := A.rankR_ge_of_budget hsync hreset hT
  have hloss := hdrop n hn₀ ι A hconn hsync hclasses ((n:ℝ)^(2+η/2)) ((n:ℝ)^(2+η))
    (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith only [hη,hρ])) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith only [hη,hg])) hgap hrank
  obtain ⟨v, hv, he⟩ := A.exists_minRank (powerBudget n (2+η))
  have hv' : (v.length:ℝ) ≤ (n:ℝ)^(2+η) :=
    (Nat.cast_le.mpr hv).trans (Nat.floor_le (by positivity))
  refine ⟨v, Nat.le_floor ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ) ≤ 4)).trans hhg
  intro z hz
  have hcash := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv' hC)
    (sq_nonneg (n:ℝ))).trans hprice
  exact (hcash.trans_lt hloss).trans_le
    (sub_le_sub (Nat.cast_le.mpr (A.minRank_le hz))
      (Nat.cast_le.mpr ((A.rank_append_le_right z v).trans_eq he)))

end Cerny.Scale
