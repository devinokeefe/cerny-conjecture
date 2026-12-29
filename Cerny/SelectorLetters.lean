module

public import Cerny.SelectorPowers
public import Cerny.Selector

/-!
# Case B, Parts 3.4 and 4.1. The physical word lengths

A stage contains one fan, a route and the second compression word.
All stages together occupy at most a tenth of the privacy horizon.
The same cutoff covers the entire command schedule of Part 4.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales

variable {α : Type*} {n : ℕ} {A : DFA α (Fin n)} {β θ r R : ℝ}

structure LetterBounds (S : A.PrivateSelector β θ) (d : List α) (R : ℝ) : Prop where
  twice : path n R + path n R ≤ Lists.limit n θ
  command : 2 * n + letters n R 160 + (S.a ++ S.b).length ≤ 3 * letters n R 160
  allSlots : slots R * (3 * letters n R 160) ≤ path n R
  plusD : path n R + path n R + d.length ≤ horizon n R
  terminal : reserve n R + path n R + path n R ≤ horizon n R

namespace Sizes

variable (h : Sizes n r R)

include h

theorem within_path {a : ℕ} (ha : 33 ≤ a) :
    letters n R a ≤ path n R := by
  have ht : (10 : ℝ) ≤ R ^ 1 := by rw [pow_one]; linarith only [h.Rbig]
  have ht' : ((10 : ℕ) : ℝ) ≤ R ^ 1 := by simpa using ht
  have hm : 10 * letters n R a ≤ letters n R 32 :=
    floor_product h.R1 ht' le_rfl ha
  unfold path horizon
  omega

theorem command_schedule :
    slots R * (3 * letters n R 160) ≤ path n R := by
  have hr := h.Rpos
  have hslots : (((30 * slots R : ℕ)) : ℝ) ≤ R ^ 49 := by
    push_cast
    have hb : (slots R : ℝ) ≤ R ^ 48 := Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (30 : ℝ))).trans
      (h.grow (by norm_num) (by decide))
  apply (Nat.le_div_iff_mul_le (by decide : (0 : ℕ) < 10)).mpr
  exact le_trans (le_of_eq (by ring)) (floor_product (c := 32) h.R1 hslots
    (le_rfl : letters n R 160 ≤ _) (by decide))

theorem route_schedule :
    (stages R + 1) * (2 * letters n R 1440) ≤ path n R := by
  have hs : (stages R : ℝ) ≤ R ^ (1200 + 1) := h.ceil_pow _
  have hb : (((20 * (stages R + 1) : ℕ)) : ℝ) ≤ R ^ 1202 := by
    push_cast
    apply le_trans _ (h.grow (by norm_num : (40 : ℝ) ≤ 1000000) (by decide : 1200 + 1 < 1202))
    linarith only [hs, one_le_pow₀ h.R1 (n := 1200 + 1)]
  apply (Nat.le_div_iff_mul_le (by decide : (0 : ℕ) < 10)).mpr
  exact le_trans (le_of_eq (by ring)) (floor_product (c := 32) h.R1 hb
    (le_rfl : letters n R 1440 ≤ _) (by decide))

theorem route_stage (hR : R = (n : ℝ) ^ (θ / 8))
    (S : A.PrivateSelector β θ) {c w : List α}
    (hc : A.CompressionWord (A.fullImage w) θ 180 c) :
    fan R * (2 * n + S.b.length) + n + c.length ≤ 2 * letters n R 1440 := by
  have hn : n ≤ letters n R 32768 := floor_duration h.R1 h.large (by decide)
  have hb : S.b.length ≤ letters n R 32768 := by
    rw [floor_normalize h.npos hR (by norm_num : ((32768 : ℕ) : ℝ) / 8 = 4096)]
    exact S.lenB
  have hcost : c.length ≤ letters n R 1440 := by
    rw [floor_normalize h.npos hR (by norm_num : ((1440 : ℕ) : ℝ) / 8 = 180)]
    exact hc.len
  have hf : (((3 * fan R + 1 : ℕ)) : ℝ) ≤ R ^ 3202 := by
    push_cast
    have hf' : (fan R : ℝ) ≤ R ^ (3200 + 1) := h.ceil_pow _
    apply le_trans _ (h.grow (by norm_num : (4 : ℝ) ≤ 1000000) (by decide : 3200 + 1 < 3202))
    linarith only [hf', one_le_pow₀ h.R1 (n := 3200 + 1)]
  rw [two_mul (letters n R 1440)]
  apply Nat.add_le_add _ hcost
  calc
    _ ≤ fan R * (3 * letters n R 32768) + letters n R 32768 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) hn
    _ = (3 * fan R + 1) * letters n R 32768 := by ring
    _ ≤ _ := floor_product h.R1 hf le_rfl (by decide)

theorem letter_bounds (hR : R = (n : ℝ) ^ (θ / 8)) (ht : 0 ≤ θ)
    (S : A.PrivateSelector β θ) {d w : List α}
    (hd : A.CompressionWord (A.fullImage w) θ 32 d) :
    LetterBounds S d R := by
  have hn : n ≤ letters n R 320 := floor_duration h.R1 h.large (by decide)
  have ha : (S.a ++ S.b).length ≤ 2 * letters n R 320 := by
    rw [floor_normalize h.npos hR (by norm_num : ((320 : ℕ) : ℝ) / 8 = 40)]
    exact S.lenAB ht
  have hi : ((4 : ℕ) : ℝ) ≤ R ^ 1 := by rw [pow_one]; push_cast; linarith only [h.Rbig]
  have hb : 4 * letters n R 320 ≤ letters n R 160 :=
    floor_product h.R1 hi le_rfl (by decide)
  have hd' : d.length ≤ path n R := by
    apply le_trans _ (h.within_path (by decide : 33 ≤ 256))
    rw [floor_normalize h.npos hR (by norm_num : ((256 : ℕ) : ℝ) / 8 = 32)]
    exact hd.len
  refine ⟨?_, by omega, h.command_schedule, ?_, ?_⟩
  · rw [← horizon_eq h.npos hR]
    unfold path
    omega
  · unfold path at *
    omega
  · unfold reserve path
    omega

end Sizes

end Cerny.Phase.Scales
