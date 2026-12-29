module

public import Cerny.RecordsStopMixer

/-!
# Subquadratic mixing. The common polynomial cost margins

Prefix length, number of insertions, blind probe allowance, fibre
cutoff and number of probes are controlled by one growing r.
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

structure Scale (n : ℕ) (r : ℝ) : Prop where
  big : 1000 ≤ r
  mass : r^50 ≤ n
  log : Real.log ((n:ℝ)+1) ≤ r

def batches (n : ℕ) (r : ℝ) (a : ℕ) := ⌊(n:ℝ)/r^a⌋₊
def cutoff (r : ℝ) := ⌈r^8⌉₊
def probes (r : ℝ) := ⌈r^28⌉₊

namespace Scale

variable {r : ℝ} (s : Scale n r)
include s

theorem r1 : 1 ≤ r := by linarith only [s.big]
theorem rp : 0 < r := zero_lt_one.trans_le s.r1
theorem rn : r ≤ n := (show r ≤ r^50 from le_self_pow₀ s.r1 (by decide)).trans s.mass
theorem n1 : 1 ≤ (n:ℝ) := s.r1.trans s.rn
theorem np : 0 < (n:ℝ) := zero_lt_one.trans_le s.n1

theorem ceil (a : ℕ) : (⌈r^a⌉₊:ℝ) ≤ r^(a+1) := by
  rw [pow_succ]
  have h := one_le_pow₀ s.r1 (n:=a)
  linarith only [Nat.ceil_lt_add_one (pow_nonneg s.rp.le a),h,
    mul_le_mul_of_nonneg_left s.big (pow_nonneg s.rp.le a)]

theorem upper (a : ℕ) : (batches n r a:ℝ) ≤ n/r^a :=
  Nat.floor_le (by have := s.rp; positivity)

theorem lower (a : ℕ) (ha : a < 50) :
    (n:ℝ)/r^(a+1) ≤ batches n r a := by
  have hp := s.rp
  have h : 1 ≤ (n:ℝ)/r^(a+1) :=
    (one_le_div (by positivity)).mpr ((pow_le_pow_right₀ s.r1 ha).trans s.mass)
  have hmul : (n:ℝ)/r^(a+1)*r = n/r^a := by
    rw [pow_succ]
    field_simp
  have hlt : (n:ℝ)/r^a < batches n r a + (1:ℝ) := Nat.lt_floor_add_one _
  linarith only [h,hmul,hlt,mul_le_mul_of_nonneg_left s.big
    (show 0 ≤ (n:ℝ)/r^(a+1) by positivity)]

theorem pos (a : ℕ) (ha : a < 50) : 0 < batches n r a := by
  have hp := s.rp
  have hn := s.np
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (s.lower a ha))

theorem simple (a : ℕ) : batches n r a ≤ n := by
  apply (Nat.cast_le (α:=ℝ)).mp
  exact (s.upper a).trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ s.r1))

theorem slots : batches n r 8 ≤ n * cutoff r :=
  (s.simple 8).trans (Nat.le_mul_of_pos_right n
    (Nat.ceil_pos.mpr (pow_pos s.rp _)))

theorem probe_fit :
    (n:ℝ)^2 * Real.exp (-(1/r^26)*(probes r:ℝ)) < 1 := by
  have hn := s.np
  have hp := s.rp
  have hlog := (Real.log_le_log hn (show (n:ℝ) ≤ n+1 by linarith)).trans s.log
  rw [← Real.exp_log (show 0 < (n:ℝ)^2 by positivity), ← Real.exp_add,
    Real.exp_lt_one_iff,Real.log_pow,Nat.cast_ofNat]
  have hm : r^2 ≤ 1/r^26 * (probes r:ℝ) := by
    have h : r^28 ≤ (probes r:ℝ) := Nat.le_ceil _
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/r^26))
    field_simp
    norm_num
  nlinarith only [hm,hlog,s.big]

theorem hours (hl : (L:ℝ) ≤ n*r) :
    ((batches n r 2 * n + batches n r 8 * L : ℕ) : ℝ) ≤
      2 * ((n:ℝ)^2/r^2) := by
  have hp := s.rp
  have hn := s.np
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ n/r^2 * (n:ℝ) + n/r^8 * ((n:ℝ)*r) :=
      add_le_add (mul_le_mul_of_nonneg_right (s.upper 2) hn.le)
        (mul_le_mul (s.upper 8) hl (Nat.cast_nonneg _) (by positivity))
    _ = (n:ℝ)^2/r^2 + (n:ℝ)^2/r^7 := by field_simp
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ s.r1 (by decide)))

theorem time_le (hl : (L:ℝ) ≤ n*r) :
    batches n r 2 * n + batches n r 8 * L ≤ n^2 := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_pow]
  apply (s.hours hl).trans
  rw [← mul_div_assoc,div_le_iff₀ (by have := s.rp; positivity)]
  exact (mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left (by nlinarith only [s.big]) (sq_nonneg _))

end Scale

end Cerny.Short
