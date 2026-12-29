module

public import Cerny.MarkerStatement
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# G. Choosing exponents for one growth step

The gain is uniform in the automaton, the two laws and the alphabet of
the partition. Each power margin below is fixed before the size n.
-/

@[expose] public section
noncomputable section
namespace Cerny.Marker

open Finset Filter Real

variable {n k : ℕ} {s a g δ β ξ τ : ℝ}

structure Margins (n k : ℕ) (s a g δ β ξ τ : ℝ) : Prop where
  room : 1 < (n:ℝ)
  pos : 0 < τ
  vertices : 2*τ ≤ s
  error : 5*τ ≤ a
  volume : g + 8*τ ≤ s + a
  linear : g + 3*τ ≤ 1
  losses : 2*τ ≤ ξ
  repetitions : 3 ≤ τ * k
  large : 4 ≤ (n:ℝ)^τ
  seed : 16 ≤ (n:ℝ)^τ * δ^k
  cap : 1 ≤ (n:ℝ)^τ * β

theorem eventual_margins (hs : 0 < s) (ha : 0 < a) (hg : g < 1)
    (hsg : g < s+a) (hδ : 0 < δ) (hβ : 0 < β) (hξ : 0 < ξ) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, Margins n k s a g δ β ξ τ := by
  let τ := min (s/2) (min (a/5) (min ((s+a-g)/8) (min ((1-g)/3) (ξ/2))))
  have ht : 0 < τ := by
    have hh := sub_pos.mpr hsg
    have hh' := sub_pos.mpr hg
    unfold τ
    positivity
  have hle : τ ≤ min (s/2) (min (a/5) (min ((s+a-g)/8) (min ((1-g)/3) (ξ/2)))) := le_rfl
  simp only [le_min_iff] at hle
  obtain ⟨k,hk⟩ := exists_nat_gt (3/τ)
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^τ) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  refine ⟨τ,ht,k,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ), hlim.eventually (eventually_ge_atTop 4),
    hlim.eventually (eventually_ge_atTop (16/δ^k)),
    hlim.eventually (eventually_ge_atTop (1/β))] with n hn hl hδ' hβ'
  refine ⟨by exact_mod_cast hn,ht,?_,?_,?_,?_,?_,?_,hl,
    (div_le_iff₀ (pow_pos hδ k)).mp hδ', (div_le_iff₀ hβ).mp hβ'⟩
  · linarith only [hle]
  · linarith only [hle]
  · linarith only [hle]
  · linarith only [hle]
  · linarith only [hle]
  rw [mul_comm]
  exact ((div_lt_iff₀ ht).mp hk).le

namespace Margins

variable (m : Margins n k s a g δ β ξ τ)
include m

theorem npos : 0 < (n:ℝ) := zero_lt_one.trans m.room

theorem big : 1 < (n:ℝ)^(s-τ) := by
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)<4) (m.large.trans
    (rpow_le_rpow_of_exponent_le m.room.le (by linarith only [m.vertices])))

theorem retained {U : Finset (Fin n)} (hδ : 0 ≤ δ) (hu : (n:ℝ)^s / 8 ≤ U.card) :
    (n:ℝ)^(s-τ) ≤ U.card * δ^k - n * ((n:ℝ)^2 * ((n:ℝ)^(-τ))^k) := by
  have hp := m.npos
  have hkeep : 2 * (n:ℝ)^(s-τ) ≤ U.card * δ^k := by
    calc
      _ = (16/8) * (n:ℝ)^(s-τ) := by ring
      _ ≤ (((n:ℝ)^τ * δ^k)/8) * (n:ℝ)^(s-τ) := by gcongr; exact m.seed
      _ = (n:ℝ)^s / 8 * δ^k := by
        have he : (n:ℝ)^τ * (n:ℝ)^(s-τ) = (n:ℝ)^s := by
          rw [← rpow_add hp, show τ + (s-τ) = s by ring]
        rw [← he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (pow_nonneg hδ _)
  have herr : (n:ℝ) * ((n:ℝ)^2 * ((n:ℝ)^(-τ))^k) ≤ 1 := by
    calc
      _ = (n:ℝ)^(1:ℝ) * ((n:ℝ)^(2:ℝ) * (n:ℝ)^(-τ * k)) := by
        rw [rpow_mul_natCast hp.le]; norm_num
      _ = (n:ℝ)^(1 + (2 + -τ * k)) := by rw [← rpow_add hp, ← rpow_add hp]
      _ ≤ (n:ℝ)^(0:ℝ) :=
        rpow_le_rpow_of_exponent_le m.room.le (by linarith only [m.repetitions])
      _ = _ := rpow_zero _
  linarith only [hkeep,herr,m.big]

end Margins
end Cerny.Marker
