module

public import Cerny.S2Mask

/-!
# S2(2). A fixed quadratic budget for small clique fibres

The multiplier depends only on the statistical integer, the fixed
rank price and the lower bound on joint occurrences. All charges are
on the new command. The selector itself is not charged.
-/

@[expose] public section
noncomputable section

namespace Cerny.Stat.Mask

open Finset Sparse

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {α δ : ℝ}
    {w : Window A α δ} {j : ℕ} {P c D ε η : ℝ}

def multiplier (j : ℕ) (P c : ℝ) :=
  max (4 * P / c) (4 * P / (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)))

def radius (j : ℕ) (P c : ℝ) := 1 / (1 + multiplier j P c)

theorem multiplier_nonneg (j : ℕ) (hp : 0 ≤ P) (hc : 0 < c) :
    0 ≤ multiplier j P c := le_max_of_le_left (by positivity)

theorem radius_bounds (j : ℕ) (hp : 0 ≤ P) (hc : 0 < c) :
    0 < radius j P c ∧ radius j P c ≤ 1 ∧ multiplier j P c * radius j P c < 1 := by
  have hm := multiplier_nonneg j hp hc
  unfold radius
  have h : 0 < 1 + multiplier j P c := by positivity
  rw [div_le_iff₀ h, ← mul_div_assoc, div_lt_iff₀ h]
  refine ⟨by positivity, ?_, ?_⟩ <;> linarith only [hm]

variable (z : Mask w j P c D ε η)

theorem cost (hj : 1 ≤ j) (hc : 0 < c)
    (he : ε ≤ (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) / 2)
    (v : List ι) (hv : A.rank w.B - A.rank (z.z ++ v ++ w.B) ≤ w.d) :
    ((unlisted A (A.fullImage z.z) z.neighbors v).card : ℝ) ≤
        multiplier j P c * v.length / (n : ℝ)^2 ∧
      ((heavy A (A.fullImage z.z) j v).card : ℝ) ≤
        multiplier j P c * v.length / (n : ℝ)^2 := by
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hu : 0 < 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hj' (by linarith))
  have h₁ : 4 * P ≤ multiplier j P c * c := (div_le_iff₀ hc).mp (le_max_left _ _)
  have h₂ : 4 * P ≤ multiplier j P c * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) :=
    (div_le_iff₀ hu).mp (le_max_right _ _)
  have hl : 0 ≤ (v.length : ℝ) / (n : ℝ)^2 := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hc
    have h := z.unlisted_price v hv
    have hm := mul_le_mul_of_nonneg_right h₁ hl
    simp only [div_eq_mul_inv] at h hm ⊢
    linarith only [h, hm]
  · apply le_of_mul_le_mul_left _ hu
    have h := z.heavy_price v hv
    have hm := mul_le_mul_of_nonneg_right h₂ hl
    have hd := mul_le_mul_of_nonneg_right he
      (Nat.cast_nonneg (α := ℝ) (heavy A (A.fullImage z.z) j v).card)
    simp only [div_eq_mul_inv] at h hm hd ⊢
    linarith only [h, hm, hd]

theorem cost_short (hj : 1 ≤ j) (hc : 0 < c)
    (he : ε ≤ (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) / 2)
    (v : List ι) (hv : v.length ≤ w.H) :
    ((unlisted A (A.fullImage z.z) z.neighbors v).card : ℝ) ≤
        multiplier j P c * v.length / (n : ℝ)^2 ∧
      ((heavy A (A.fullImage z.z) j v).card : ℝ) ≤
        multiplier j P c * v.length / (n : ℝ)^2 :=
  z.cost hj hc he v (z.fits v hv)

theorem zero_collisions (hj : 1 ≤ j) (hp : 0 ≤ P) (hc : 0 < c)
    (he : ε ≤ (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) / 2)
    (v : List ι) (hv : (v.length : ℝ) ≤ radius j P c * (n : ℝ)^2) :
    unlisted A (A.fullImage z.z) z.neighbors v = ∅ ∧
      heavy A (A.fullImage z.z) j v = ∅ := by
  obtain ⟨_, hr, hk⟩ := radius_bounds j hp hc
  have hn : 0 < (n : ℝ) := by
    have hn' := A.card_pos
    rw [Fintype.card_fin] at hn'
    exact Nat.cast_pos.mpr hn'
  have ht : v.length ≤ w.H := by
    apply le_trans _ (w.f.base.trans w.f.room)
    have h := hv.trans (mul_le_of_le_one_left (sq_nonneg (n : ℝ)) hr)
    exact_mod_cast h
  have hu : multiplier j P c * v.length / (n : ℝ)^2 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left hv (multiplier_nonneg j hp hc)).trans_lt
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hk (by positivity)
  have hz (X : Finset (Fin n)) (he' : (X.card : ℝ) ≤ multiplier j P c * v.length / (n : ℝ)^2) :
      X = ∅ := by
    apply card_eq_zero.mp
    have h : X.card < 1 := by exact_mod_cast he'.trans_lt hu
    omega
  obtain ⟨ha, hb⟩ := z.cost_short hj hc he v ht
  exact ⟨hz _ ha, hz _ hb⟩

/-- Each fibre induces a clique in the single sparse neighbor graph. -/
theorem clique (hj : 1 ≤ j) (hp : 0 ≤ P) (hc : 0 < c)
    (he : ε ≤ (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) / 2)
    (v : List ι) (hv : (v.length : ℝ) ≤ radius j P c * (n : ℝ)^2)
    {x y : Fin n} (hx : x ∈ A.fullImage z.z) (hy : y ∈ A.fullImage z.z)
    (hne : x ≠ y) (h : A.evalFrom x v = A.evalFrom y v) :
    y ∈ z.neighbors x := by
  by_contra ha
  have hm : x ∈ unlisted A (A.fullImage z.z) z.neighbors v := by
    simp only [unlisted, mem_filter]
    exact ⟨hx, y, hy, hne, ha, h⟩
  rw [(z.zero_collisions hj hp hc he v hv).1] at hm
  exact notMem_empty x hm

/-- The fibre bound holds for every output, including those outside the image. -/
theorem fibre (hj : 1 ≤ j) (hp : 0 ≤ P) (hc : 0 < c)
    (he : ε ≤ (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) / 2)
    (v : List ι) (hv : (v.length : ℝ) ≤ radius j P c * (n : ℝ)^2)
    (y : Fin n) :
    ((A.fullImage z.z).filter (fun x => A.evalFrom x v = y)).card ≤ j := by
  by_contra! ha
  obtain ⟨x, hhx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt ha)
  obtain ⟨hx, rfl⟩ := mem_filter.mp hhx
  have hm : x ∈ heavy A (A.fullImage z.z) j v := mem_filter.mpr ⟨hx, ha⟩
  rw [(z.zero_collisions hj hp hc he v hv).2] at hm
  exact notMem_empty x hm

end Cerny.Stat.Mask
