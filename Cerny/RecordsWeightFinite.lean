module

public import Cerny.RecordsWeightSize

/-! # G. One finite weighted calibration with explicit expense. -/

@[expose] public section
noncomputable section

namespace Cerny.Weight

open Stat Diffuse Rowan Chart

universe u

variable {n k T H B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z : Finset (Fin n)} {G F : Draw ι} {ρ c M E : ℝ}
    {a w : List ι} {p : Fin n → ℝ}

variable {J t : ℕ} {b p₀ ε : ℝ}

def lower (t k : ℕ) := (1 / (2:ℝ)^(t+1)) / ((k:ℝ)+1)

theorem lower_pos (t k : ℕ) : 0 < lower t k := by unfold lower; positivity

theorem lower_le (t k : ℕ) : lower t k ≤ 1 := by
  unfold lower
  rw [div_le_iff₀ (by positivity), one_mul]
  exact (div_le_self zero_le_one (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (by simp)

theorem finite (g : Route A Y G B d ρ)
    (hJ : 1 ≤ J) (hc : 1 / (4*(J:ℝ)) ≤ lower t k / 8)
    (hp : 0 ≤ p₀)
    (hb : b = (Y.card : ℝ) / A.rank w) (hr : |b - (k:ℝ)| ≤ 1 / 10)
    (hprice : ∀ v : List ι, (A.rank w : ℝ) - (A.act (A.fullImage w) v).card ≤ p₀ * v.length)
    (ha : 0 ≤ ε)
    (he : 2 * (ρ + (2 * d + (((t + 4) * d : ℕ) : ℝ)) / Y.card) ≤ ε)
    (hs : ε^t * n < 1)
    (homit : (↑((t+4)*d) : ℝ) ≤ M)
    (hdev : penalty k (radius J) * (2*d + 4*(p₀*w.length + p₀*B + n*ρ)) ≤ M)
    (hbill : 32 * J * (p₀*(T + (↑((t+1)*B):ℝ)) + n*ρ) ≤ E) :
    ∃ X Z u p, Calibration A Y G X Z u p k (lower t k) T M E := by
  have hY := g.positive
  have hw : 0 < (A.rank w : ℝ) := Nat.cast_pos.mpr (A.rank_pos w)
  have hb' : 0 < b := hb.symm ▸ div_pos hY hw
  have hscale : b⁻¹ * (Y.card : ℝ) = A.rank w := by rw [hb]; field_simp
  have hε : b⁻¹ * Y.card * ρ ≤ n * ρ := by
    rw [hscale]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((A.rank_le_card w).trans_eq (Fintype.card_fin n))) g.nonneg
  have hε' : 0 ≤ n * ρ := mul_nonneg (Nat.cast_nonneg _) g.nonneg
  let q := b⁻¹ • row A Y G
  have hn (x : Fin n) : 0 ≤ q x := mul_nonneg (inv_nonneg.mpr hb'.le) (row_nonneg ..)
  have hm : ∑ x, q x = A.rank w := by
    simp only [q, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, row_mass, hscale]
  have he' : Excess A q B 1 p₀ (n * ρ) := by
    have ha := excess_scaled g.nonempty (A.fullImage_nonempty w) g.mix g.room
      (inv_nonneg.mpr hb'.le) zero_le_one (hscale.trans (one_mul _).symm) hp hprice
    rw [one_mul] at ha
    exact ha.increase le_rfl hε
  have hrank (v : List ι) : (A.rank w : ℝ) - A.rank v ≤ p₀ * v.length :=
    (sub_le_sub_left (Nat.cast_le.mpr (Finset.card_le_card (A.act_subset_fullImage _ v)))
      _).trans (hprice v)
  obtain ⟨u, z⟩ := exists_min A (radius J) hp q
  let Z := good A Y q u k (radius J)
  have ht (x : Fin n) (hx : x ∈ Z) : |A.pushRow u q x - 1| ≤ radius J :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hδ := radius_pos hJ
  have hs' : (∑ x, |b*q x - setRow Y x|) ≤ 2*(d:ℝ) := by
    simp only [q, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hb'.ne']
    exact g.close
  have hi := input_of_deviation hb' hr hδ hs'
    (z.bounds hδ.le (radius_le hJ) hn hm he' hrank).2
  obtain ⟨F,X,hX,hF,hX',hP⟩ := g.floor_mixer ha he hs
  let p := b⁻¹ • row A Y (G.append F)
  refine ⟨X,Z,u,p,⟨hi.size,hi.miss.trans hdev⟩, hX, ?_, lower_pos .., lower_le .., ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hX]
    exact (Nat.cast_le.mpr hX').trans homit
  · intro x hx
    simp only [p, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, lower]
    exact div_le_div₀ (row_nonneg ..) (hP.floor x hx) hb'
      (by linarith only [le_abs_self (b-k),hr])
  · intro x hx
    simp [p, hP.outside x hx]
  · intro v hv
    have hf (j) : (F.word j).length + B ≤ (t+1)*B := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_right (hF j) _
    have hh := Minimizes.tested hJ z g.nonempty g.mix hb' g.room hp ht hf le_rfl hε hε' v
    refine (G.law.mean_mono ?_).trans (hh.trans (le_trans ?_ hbill))
    · intro i
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hy,hfar⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy, hc.trans (by
        simpa only [p, map_smul, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul] using hfar)⟩
    · gcongr

end Cerny.Weight

