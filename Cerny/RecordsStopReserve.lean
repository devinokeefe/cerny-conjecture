module

public import Cerny.RecordsStopUniversal
public import Cerny.RecordsStrict

/-!
# Common selector. Finite cost margins

With m dense, r large and 1000 n ≤ r m, returns through n³/r⁴ cost
at most n/r² in rank. Use independent marks of density 1/r².
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}


structure Reserve (n m : ℕ) (r : ℝ) : Prop where
  big : 1000 ≤ r
  dense : 1000 * (n : ℝ) ≤ r * m
  size : m ≤ n
  pos : 0 < n

namespace Reserve

variable {m : ℕ} {r : ℝ} (z : Reserve n m r)
include z

theorem r1 : 1 ≤ r := by linarith [z.big]
theorem rp : 0 < r := zero_lt_one.trans_le z.r1
theorem np : 0 < (n : ℝ) := Nat.cast_pos.mpr z.pos
theorem mp : 0 < (m : ℝ) :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by have := z.np; positivity) z.dense) z.rp.le

theorem tiny : 1/r ≤ 1/1000 := by
  exact one_div_le_one_div_of_le (by norm_num) z.big

theorem sq : 1/r^2 ≤ 1/r := by
  exact one_div_le_one_div_of_le z.rp (le_self_pow₀ z.r1 (by decide))

theorem cut : (⌊(n : ℝ)/r^2⌋₊ : ℝ) ≤ n/r^2 :=
  Nat.floor_le (by have := z.rp; positivity)

theorem term_le : (n : ℝ) / r ≤ m/1000 := by
  rw [div_le_div_iff₀ z.rp (by norm_num)]
  linarith only [z.dense]

theorem slow : (n : ℝ)/r^2 ≤ n/r := by
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left z.sq z.np.le

theorem allow (he : ρ ≤ 1/r^2) :
    allowance m ⌊(n : ℝ)/r^2⌋₊ ρ ≤ 10 * (n/r^2) := by
  have ht : m * ρ ≤ (n : ℝ)/r^2 := by
    apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)).trans
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr z.size) (sq_nonneg _)
  unfold allowance
  linarith only [ht,z.cut]

theorem error {C : ℕ} {ε : ℝ} (hC : r ≤ C) (hε : ε ≤ 1/r) (he : ρ ≤ 1/r^2) :
    ε + (ρ + (2 * (⌊(n : ℝ)/r^2⌋₊:ℝ) +
      (n / (C : ℝ) + ⌊(n : ℝ)/r^2⌋₊)) / m) ≤ 1/4 := by
  have hc : (n : ℝ)/C ≤ n/r := div_le_div_of_nonneg_left z.np.le z.rp hC
  have hs : (2 * (⌊(n : ℝ)/r^2⌋₊:ℝ) +
      (n / (C : ℝ) + ⌊(n : ℝ)/r^2⌋₊)) / m ≤ 4/1000 := by
    rw [div_le_iff₀ z.mp]
    linarith only [hc,z.term_le,z.cut,z.slow]
  linarith only [hε,he,hs,z.tiny,z.sq]

omit z in
theorem pair_le (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ)^2 := by
  have h : n.choose 2 ≤ n^2 := by have := DFA.twice_choose_two_le n; omega
  exact_mod_cast h

theorem cost {b : List ι} (hb : (b.length : ℝ) ≤ (n:ℝ)^3/r^4) :
    seedPrice n (r/n^2) (1/r^2) b ≤ 2 * (n/r) := by
  have hp := z.rp
  have hn := z.np
  unfold seedPrice
  calc
    _ ≤ r / n^2 * (n * (1/r^2) * (n:ℝ)^2 + n^3/r^2) := by
      gcongr
      · exact pair_le n
      · exact hb.trans (div_le_div_of_nonneg_left (by positivity)
          (by positivity) (pow_le_pow_right₀ z.r1 (by decide)))
    _ = _ := by field_simp; ring

theorem budget {b : List ι} (hb : (b.length : ℝ) ≤ (n:ℝ)^3/r^4) (he : ρ ≤ 1/r^2) :
    4 * (⌊(n : ℝ)/r^2⌋₊:ℝ) + 7 * allowance m ⌊(n : ℝ)/r^2⌋₊ ρ +
      8 * seedPrice n (r/n^2) (1/r^2) b < m := by
  linarith only [z.mp,z.cut,z.slow,z.allow he,z.cost hb,z.term_le]

theorem duration {b u : List ι} (hb : (b.length : ℝ) ≤ (n:ℝ)^3/r^4) (he : ρ ≤ 1/r^2)
    (hu : (u.length : ℝ) ≤ allowance m ⌊(n : ℝ)/r^2⌋₊ ρ * n.choose 2) :
    ((b ++ u).length : ℝ) ≤ 11 * ((n:ℝ)^3/r^2) := by
  have hp := z.rp
  have hn := z.np
  have hh := hu.trans (mul_le_mul (z.allow he) (pair_le n) (Nat.cast_nonneg _)
    (by positivity))
  have hh' : (b.length : ℝ) ≤ (n:ℝ)^3/r^2 :=
    hb.trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ z.r1 (by decide)))
  rw [List.length_append, Nat.cast_add]
  have h : 10 * ((n:ℝ)/r^2) * n^2 = 10 * ((n:ℝ)^3/r^2) := by ring
  linarith only [hh,hh',h]

theorem short_loss {a : ℝ} (ha : a ≤ 4 * ((n:ℝ)^3/r^4)) :
    r/n^2 * a ≤ (n : ℝ)/r^2 := by
  have hp := z.rp
  have hn := z.np
  apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ r/(n:ℝ)^2)).trans
  field_simp
  nlinarith [z.big]

end Reserve

end Cerny.Rowan
