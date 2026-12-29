module

public import Cerny.ChartChoose

/-!
# Case B, Part 6.3. Finite construction of the chart

The fixed trajectory word ends in the original return word and is
short compared with the stable interval. The lower rank estimate
uses the image of the entire old chart through this word and the
chosen suffix. No injectivity on that chart is assumed.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {n T H : ℕ} {δ x s ε : ℝ} {α Ω : Type*} [Fintype Ω]
    {A : DFA α (Fin n)} {d : FiniteLaw Ω} {W : Ω → List α} {w : List α}

theorem Control.physical (c : Control n δ x s ε)
    (q : StableImage A (A.fullImage w) T H x)
    (hd : δ * n ≤ A.rank w) (hp : A.Protected (A.fullImage w) H)
    (hR : ∀ u : List α, u.length ≤ H →
      (A.rank w : ℝ) - A.rank (w ++ (u ++ w)) ≤ n / x)
    (hW : ∀ i, (W i).length ≤ 2 * T) (hm : Mixer A d W ε) :
    Nonempty (Physical A (A.fullImage w) d W δ (δ / 100) T H s (n / s)) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr c.hn
  have hs : 0 < s := zero_lt_one.trans_le c.scale
  have hx := hs.trans_le c.le
  have hδ : δ ≤ 1 := by
    have hw : (A.rank w : ℝ) ≤ n := by
      exact_mod_cast (A.rank_le_card w).trans_eq (Fintype.card_fin n)
    exact (mul_le_mul_iff_left₀ hn).mp (by simpa only [one_mul] using hd.trans hw)
  obtain ⟨k, v, hk, hk', hkr, hv, hsub, ⟨hf⟩⟩ := c.choose q hd hR hW hm
  obtain ⟨hcost, hl, hl'⟩ := c.budget q.margin
  have hcover := q.covers
  have hroom := q.room
  have hgap := multiplicity_gap hδ hk'
  have hlt : (k : ℝ) < (1 - δ / 100) * (k + 1) := by
    have ht := c.density
    have hk1 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    linarith only [hgap, mul_pos hk1 ht]
  have hupper : (A.rank v : ℝ) ≤ A.rank q.a := Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hnear (u : List α) (hu : u.length ≤ 5 * q.L) :
      (A.rank q.a : ℝ) - (A.act (A.fullImage v) u).card ≤ n / (2 * s) := by
    have hact := A.act_subset_fullImage (A.fullImage q.a) (v ++ u)
    rw [DFA.fullImage_append] at hact
    exact (sub_le_sub_left (Nat.cast_le.mpr (Finset.card_le_card hact)) _).trans
      ((q.stable _ (by rw [List.length_append]; omega)).trans
        (stable_error_bound c.density hn hs hx c.ratio))
  have he : (n : ℝ) / (2 * s) + n / (2 * s) = n / s := by ring
  have he' : 0 ≤ (n : ℝ) / (2 * s) := by positivity
  refine ⟨⟨v, k, q.L, c.ℓ * (3 * q.K), hk, hk', hgap, by omega, hv, hcost, hl,
    by omega, ?_, ?_, ?_, hf⟩⟩
  · have h := hnear [] (by simp)
    rw [DFA.act_nil] at h
    change (A.rank q.a : ℝ) - A.rank v ≤ _ at h
    change |(k : ℝ) * A.rank w - A.rank v| ≤ _
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hkr).1, hupper, he, he'],
      by linarith only [(abs_le.mp hkr).2, h, he]⟩
  · intro u hu
    linarith only [hupper, hnear u hu, he, he']
  · intro u hu
    exact hf.cap hp hW (by omega) (by linarith only [hδ]) hlt

end Cerny.Chart
