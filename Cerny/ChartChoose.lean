module

public import Cerny.ChartBad
public import Cerny.ChartControl

/-!
# Case B, Part 6.3. Choosing one integer and one common path

All probabilities refer to the same mixer W. Only the protected set
R and the loss on R under a short word followed by w are used.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {n T H : ℕ} {δ x s ε : ℝ} {α Ω : Type*} [Fintype Ω]
    {A : DFA α (Fin n)} {d : FiniteLaw Ω} {W : Ω → List α} {w : List α}

theorem Control.choose (c : Control n δ x s ε)
    (q : StableImage A (A.fullImage w) T H x)
    (hd : δ * n ≤ A.rank w)
    (hR : ∀ u : List α, u.length ≤ H →
      (A.rank w : ℝ) - A.rank (w ++ (u ++ w)) ≤ n / x)
    (hW : ∀ i, (W i).length ≤ 2 * T) (hm : Mixer A d W ε) :
    ∃ (k : ℕ) (v : List α), 1 ≤ k ∧ (k : ℝ) * δ ≤ 2 ∧
      |(k : ℝ) * A.rank w - A.rank q.a| ≤ n / (2 * s) ∧
      v.length ≤ c.ℓ * (3 * q.K) ∧ A.fullImage v ⊆ A.fullImage q.a ∧
      Nonempty (TranslateFloor A (meanCounts A (A.fullImage w) d W)
        (A.fullImage v) k (δ / 100) (c.ℓ * (3 * q.K))) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr c.hn
  have hs : 0 < s := zero_lt_one.trans_le c.scale
  have hx := hs.trans_le c.le
  have hcard (u : List α) : (A.rank u : ℝ) ≤ n := by
    exact_mod_cast (A.rank_le_card u).trans_eq (Fintype.card_fin n)
  have hδ : δ ≤ 1 := by
    exact (mul_le_mul_iff_left₀ hn).mp (by simpa only [one_mul] using hd.trans (hcard w))
  obtain ⟨_, hl, hl'⟩ := c.budget q.margin
  have htime (i : Ω) : (W i ++ q.a).length ≤ 3 * q.K := by
    rw [List.length_append]
    have := q.len
    have := q.covers
    specialize hW i
    omega
  have hleft (i : Ω) : (A.rank q.a : ℝ) - A.rank (q.a ++ (W i ++ q.a)) ≤ 221 * n / x := by
    rw [DFA.rank, DFA.rank, DFA.fullImage_append]
    exact q.stable _ (by have := htime i; omega)
  have hright (i : Ω) : (A.rank w : ℝ) - A.rank (w ++ (W i ++ q.a ++ w)) ≤ n / x :=
    hR _ (by have := htime i; have := q.room; omega)
  obtain ⟨k, hk₀⟩ := hm.integer_count hleft hright
  have he := error_bound c.density hn hd (Nat.cast_pos.mpr (A.rank_pos q.a))
    (hcard q.a) hs hx c.ratio c.mixer
  have hk := hk₀.trans he
  obtain ⟨hk₁, hk₂⟩ := multiplicity_bounds hδ hn hd (Nat.cast_le.mpr q.dense)
    (hcard q.a) hs c.large hk
  have hnc := hm.return_near
    (FiniteLaw.uniformOn (A.fullImage w) (A.fullImage_nonempty w)) hleft
  have hmass : ∑ z, |k * meanCounts A (A.fullImage w) d (fun i => W i ++ q.a) z -
      setRow (A.fullImage q.a) z| ≤ n / s := by
    refine (meanCounts_error _ _ k hnc).trans ?_
    change |(k : ℝ) * A.rank w - A.rank q.a| + A.rank q.a * _ ≤ _
    have hlast : 0 ≤ 2 * ((n : ℝ) / x) / A.rank w := by positivity
    have he' := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlast)
      (Nat.cast_nonneg (A.rank q.a) : 0 ≤ (A.rank q.a : ℝ))).trans he
    exact (add_le_add hk he').trans_eq (by ring)
  have ht : 0 < δ / 100 := div_pos c.density (by norm_num)
  have hb := bad_mass (A.fullImage_nonempty w) hk₁ ht (by linarith only [hδ])
    (hm.suffix q.a) hmass
  have hrate := bad_scale c.density hn hd ht hs
    (c.mixer.trans (one_div_le_one_div_of_le hs c.le)) c.rare
  obtain ⟨v, hv, hv', hfloor⟩ := exists_translateFloor
    (meanCounts_nonneg A (A.fullImage w) d W) d ht.le c.exponent
    (q.len.trans (by omega : q.K ≤ 3 * q.K)) htime
    ((Fintype.card_fin n).trans_le c.rounds) c.pos (k := k) (fun z => by
      rw [push_meanCounts]
      exact (mul_le_mul_of_nonneg_left (hb z) (by positivity)).trans hrate)
  exact ⟨k, v, hk₁, hk₂, hk, hv, hv', hfloor⟩

end Cerny.Chart
