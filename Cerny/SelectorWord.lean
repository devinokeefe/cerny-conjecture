module

public import Cerny.SelectorScale

/-!
# Case B, Part 3.3. Uniform power compression

The word is fixed before the later test and the output set. The estimate
is uniform for every j between 0 and 180, including the two values 32
and 180 used in the private tests.
-/

@[expose] public section

noncomputable section

open Filter Cerny.Selector

namespace DFA

universe u

variable {ι : Type u} {n : ℕ} (A : DFA ι (Fin n))

/-- The short prefixes used in the assumption obey the same physical
budget as the compression word. -/
structure CompressionWord (R : Finset (Fin n)) (θ j : ℝ) (d : List ι) : Prop where
  len : d.length ≤ ⌊(n : ℝ) ^ (2 - j * θ)⌋₊
  bound : ∀ (t : List ι) (Y : Finset (Fin n)),
    (∀ v : List ι, v.length ≤ ⌊(n : ℝ) ^ (2 - j * θ)⌋₊ →
      ((A.hits R (v ++ t) Y).card : ℝ) ≤ (n : ℝ) ^ (θ / 40)) →
    ((A.hits (A.fullImage d) t Y).card : ℝ) ≤ (n : ℝ) ^ ((j + 1 / 10) * θ)

variable {A} {R : Finset (Fin n)} {δ θ j : ℝ}

theorem StronglyConnected.compression_word (hc : A.StronglyConnected)
    (hδ : 0 < δ) (hr : δ * n ≤ (R.card : ℝ))
    (hθ : 0 ≤ θ) (ht : θ ≤ 1 / 100000) (hj : 0 ≤ j) (hj' : j ≤ 180)
    {D : ℕ} (hD : 1 ≤ D) (hn : n < 2 ^ D) (hd : (D : ℝ) ≤ (n : ℝ) ^ (θ / 40))
    (hx : 2 ≤ (n : ℝ) ^ (θ / 40)) (hgain : 8 ≤ δ * (n : ℝ) ^ (θ / 40)) :
    ∃ d : List ι, A.CompressionWord R θ j d := by
  have hn1 : (1 : ℝ) ≤ n := by
    have h := A.card_pos
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hn0 := zero_lt_one.trans_le hn1
  let x := (n : ℝ) ^ (θ / 40)
  let y := (n : ℝ) ^ (j * θ)
  have hy : 1 ≤ y := Real.one_le_rpow hn1 (mul_nonneg hj hθ)
  have hcost : 2 * x * y ≤ (n : ℝ) := by
    calc
      _ ≤ x * x * y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx (by unfold x; positivity)) (zero_le_one.trans hy)
      _ = (n : ℝ) ^ (θ / 40 + θ / 40 + j * θ) := by
        unfold x y
        rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hn1
        (show θ / 40 + θ / 40 + j * θ ≤ 1 by
          linarith only [ht, mul_le_mul_of_nonneg_right hj' hθ])).trans_eq (Real.rpow_one _)
  obtain ⟨J, hjn, hlen, hM⟩ := compression_parameters hn0 hD hd hy hcost hδ hr hgain
  have hne : R.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hδ hn0).trans_le hr))
  obtain ⟨d, hd', hm⟩ := hc.exists_compression hne
    (J := J) (D := D) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hd' hm
  have hl : D * (J * n) ≤ ⌊(n : ℝ) ^ (2 - j * θ)⌋₊ := by
    rw [Real.rpow_sub hn0, Real.rpow_two]
    exact hlen
  refine ⟨d, hd'.trans hl, ?_⟩
  intro t Y ht'
  apply (hM _ (Nat.cast_nonneg _) (hm t Y x (fun v hv => ht' v (hv.trans hl)))).trans_eq
  unfold y
  rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
  push_cast
  congr 1
  ring

/-- One size threshold for all alphabets, all θ in the indicated range
and all compression exponents j in [0,180]. -/
theorem eventually_compression_word {θmin : ℝ} (hδ : 0 < δ) (hmin : 0 < θmin) :
    ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) (A : DFA ι (Fin n)) (R : Finset (Fin n)),
      A.StronglyConnected → δ * n ≤ (R.card : ℝ) →
      ∀ θ j : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → 0 ≤ j → j ≤ 180 →
      ∃ d : List ι, A.CompressionWord R θ j d := by
  have ha : 0 < θmin / 40 := by positivity
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (θmin / 40)) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_compression_stages ha, eventually_ge_atTop 1,
    hlim.eventually (eventually_ge_atTop 2),
    hlim.eventually (eventually_ge_atTop (8 / δ))] with n hh hn h₂ h₈
  obtain ⟨D, hD, hc, hd⟩ := hh
  intro ι A R hconn hr θ j ht ht' hj hj'
  have hre := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    (div_le_div_of_nonneg_right ht (by norm_num : (0 : ℝ) ≤ 40))
  exact hconn.compression_word hδ hr (hmin.le.trans ht) ht' hj hj' hD hc
    (hd.trans hre) (h₂.trans hre) ((div_le_iff₀' hδ).mp (h₈.trans hre))

end DFA
