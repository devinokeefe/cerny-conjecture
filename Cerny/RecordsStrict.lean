module

public import Cerny.RecordsQuotient
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Find

/-!
# Part 1.2. Strict records

For a fixed positive cubic coefficient, a record attains the largest reset
threshold at its size and has strictly larger excess over the cubic price
than every smaller strongly connected synchronizing automaton. Alphabets
range over all finite types in the chosen universe.
-/

@[expose] public section

namespace DFA

universe u

variable {α : Type u} {n : ℕ} (A : DFA α (Fin n))

/-- Excess of the reset threshold over a cubic benchmark. -/
noncomputable def recordExcess (ζ : ℝ) : ℝ := (A.resetThreshold : ℝ) - ζ * (n : ℝ) ^ 3

/-- A strict record is also maximal at the current state size. -/
structure StrictRecord (ζ : ℝ) : Prop where
  connected : A.StronglyConnected
  sync : A.Synchronizing
  maximal : ∀ (γ : Type u) [Fintype γ] (B : DFA γ (Fin n)),
    B.StronglyConnected → B.Synchronizing → B.resetThreshold ≤ A.resetThreshold
  strict : ∀ m : ℕ, m < n → ∀ (γ : Type u) [Fintype γ] (B : DFA γ (Fin m)),
    B.StronglyConnected → B.Synchronizing → B.recordExcess ζ < A.recordExcess ζ

theorem twice_choose_two_le (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (by omega : 2 * (n * (n - 1) / 2) ≤ n * (n - 1)).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem resetThreshold_le_cube (h : A.Synchronizing) : A.resetThreshold ≤ n ^ 3 := by
  have h1 := A.resetThreshold_le_pairs h
  rw [Fintype.card_fin] at h1
  have h2 : n.choose 2 ≤ n ^ 2 := by have := twice_choose_two_le n; omega
  calc
    _ ≤ _ := h1
    _ ≤ n * (n ^ 2) := Nat.mul_le_mul (Nat.sub_le _ _) h2
    _ = n ^ 3 := (pow_succ' n 2).symm

/-- A quantitative form of the linear-rank obstruction. -/
theorem resetThreshold_minRank_real (hs : A.Synchronizing) (t : ℕ) :
    2 * (A.resetThreshold : ℝ) ≤ 2 * (t : ℝ) + (A.minRank t : ℝ) * (n : ℝ) ^ 2 := by
  have h1 := A.resetThreshold_le_minRank hs t
  rw [Fintype.card_fin] at h1
  have hnat : 2 * A.resetThreshold ≤ 2 * t + A.minRank t * n ^ 2 := by
    apply (Nat.mul_le_mul_left 2 h1).trans
    rw [Nat.mul_add, Nat.mul_left_comm 2 (A.minRank t - 1)]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.sub_le _ _) (twice_choose_two_le n))
  exact_mod_cast hnat

/-- Existence of a strict record above any attained benchmark. -/
theorem exists_strict_record [Fintype α] {ζ B : ℝ}
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (hb : B ≤ A.recordExcess ζ) :
    ∃ m : ℕ, ∃ (γ : Type u) (_ : Fintype γ) (C : DFA γ (Fin m)),
      C.StrictRecord ζ ∧ B ≤ C.recordExcess ζ := by
  classical
  let attained (k : ℕ) := ∃ (γ : Type u) (_ : Fintype γ) (C : DFA γ (Fin k)),
    C.StronglyConnected ∧ C.Synchronizing ∧ B ≤ C.recordExcess ζ
  have ha : ∃ k, attained k := ⟨n, α, inferInstance, A, hc, hs, hb⟩
  let m := Nat.find ha
  obtain ⟨δ, hδ, D, hd, hds, hdb⟩ : attained m := Nat.find_spec ha
  let realizes (k : ℕ) := ∃ (γ : Type u) (_ : Fintype γ) (C : DFA γ (Fin m)),
    C.StronglyConnected ∧ C.Synchronizing ∧ C.resetThreshold = k
  have hdreal : realizes D.resetThreshold := ⟨δ, hδ, D, hd, hds, rfl⟩
  have hmax : realizes (Nat.findGreatest realizes (m ^ 3)) :=
    Nat.findGreatest_spec (D.resetThreshold_le_cube hds) hdreal
  obtain ⟨γ, hγ, C, hcc, hcs, he⟩ := hmax
  have maxi (δ : Type u) (hδ : Fintype δ) (D : DFA δ (Fin m))
      (hd : D.StronglyConnected) (hds : D.Synchronizing) :
      D.resetThreshold ≤ C.resetThreshold := by
    rw [he]
    by_contra! hlt
    exact Nat.findGreatest_is_greatest hlt (D.resetThreshold_le_cube hds)
      ⟨δ, hδ, D, hd, hds, rfl⟩
  have hcb : B ≤ C.recordExcess ζ :=
    hdb.trans (sub_le_sub (Nat.cast_le.mpr (maxi δ hδ D hd hds)) le_rfl)
  refine ⟨m, γ, hγ, C, ⟨hcc, hcs, maxi, ?_⟩, hcb⟩
  intro k hk τ hτ E hec hes
  apply lt_of_lt_of_le _ hcb
  by_contra! hle
  exact (Nat.find_min ha hk) ⟨τ, hτ, E, hec, hes, hle⟩

namespace StrictRecord

variable {A} {ζ : ℝ} [Fintype α] (h : A.StrictRecord ζ)
include h

open scoped Classical

theorem class_gap (r : Setoid (Fin n)) (hr : A.IsCongruence r) (hne : r ≠ ⊥)
    (x : Fin n) :
    ζ * ((n : ℝ) ^ 3 - (Fintype.card (Quotient r) : ℝ) ^ 3) <
      ((Fintype.card (Quotient r) - 1 : ℕ) : ℝ) +
      ((Fintype.card {y : Fin n // r x y} - 1 : ℕ) : ℝ) * n.choose 2 := by
  let B := A.factorDFA r hr
  let e := Fintype.equivFin (Quotient r)
  have hcard := card_factor_lt r hne
  rw [Fintype.card_fin] at hcard
  have hsync := A.factorDFA_sync r hr h.sync
  have hstrong := A.factorDFA_strong r hr h.connected
  have hlow := h.strict _ hcard α (DFA.reindex e B) (hstrong.reindex e) (hsync.reindex e)
  unfold recordExcess at hlow
  rw [reindex_resetThreshold _ _ hsync] at hlow
  have hu := A.resetThreshold_le_factor r hr h.connected h.sync x
  rw [Fintype.card_fin] at hu
  have hu' : (A.resetThreshold : ℝ) ≤ (B.resetThreshold : ℝ) +
      ((Fintype.card (Quotient r) - 1 : ℕ) : ℝ) +
      ((Fintype.card {y : Fin n // r x y} - 1 : ℕ) : ℝ) * n.choose 2 := by
    exact_mod_cast hu
  linarith

theorem class_gap_linear (hζ : 0 < ζ) (r : Setoid (Fin n))
    (hr : A.IsCongruence r) (hne : r ≠ ⊥) (x : Fin n) :
    ζ * ((n : ℝ) - (Fintype.card (Quotient r) : ℝ)) * (n : ℝ) ^ 2 <
      (Fintype.card (Quotient r) : ℝ) +
      ((Fintype.card {y : Fin n // r x y} - 1 : ℕ) : ℝ) * n.choose 2 := by
  let j := Fintype.card (Quotient r)
  have hcard := card_factor_lt r hne
  rw [Fintype.card_fin] at hcard
  have hj : (j : ℝ) < (n : ℝ) := by exact_mod_cast hcard
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hj.le 2
  have hd : ((n : ℝ) - j) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 - (j : ℝ) ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg j)]
  have hcost : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
  rw [mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd hζ.le)
    ((h.class_gap r hr hne x).trans_le (add_le_add hcost le_rfl))

theorem largeCongruences (hζ : 0 < ζ) (hn : 1 ≤ ζ * (n : ℝ)) :
    A.LargeCongruences ζ := by
  intro r hr hne
  let j := Fintype.card (Quotient r)
  have hcard := card_factor_lt r hne
  rw [Fintype.card_fin] at hcard
  have hj : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n from hcard)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have htwo (x : Fin n) : 2 ≤ Fintype.card {y : Fin n // r x y} := by
    by_contra! hl
    have hsub : Fintype.card {y : Fin n // r x y} - 1 = 0 := by omega
    have hg := h.class_gap_linear hζ r hr hne x
    rw [hsub, Nat.cast_zero, zero_mul, add_zero] at hg
    have hlow : (n : ℝ) ≤ ζ * ((n : ℝ) - j) * (n : ℝ) ^ 2 := by
      calc
        (n : ℝ) ≤ ζ * n * n := by simpa using mul_le_mul_of_nonneg_right hn hn0.le
        _ = ζ * 1 * (n : ℝ) ^ 2 := by rw [mul_one, sq, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hζ.le) (sq_nonneg _)
    exact (not_lt_of_ge ((show (j : ℝ) ≤ n by linarith).trans hlow)) hg
  have hq := card_factor_mul_le r 2 htwo
  rw [Fintype.card_fin] at hq
  have hq' : (j : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast hq
  intro x
  rw [Fintype.card_fin]
  let b := Fintype.card {y : Fin n // r x y}
  have hb : 1 ≤ b := by have := htwo x; omega
  have hgb := h.class_gap_linear hζ r hr hne x
  have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb, Nat.cast_one]
  have hmul : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast twice_choose_two_le n
  have hlow : ζ * (n : ℝ) * (n : ℝ) ^ 2 ≤
      2 * (ζ * ((n : ℝ) - j) * (n : ℝ) ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left
      (show (n : ℝ) ≤ 2 * ((n : ℝ) - j) by linarith) hζ.le
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (n : ℝ))]
  have hup : 2 * ((j : ℝ) + ((b - 1 : ℕ) : ℝ) * n.choose 2) ≤ (b : ℝ) * (n : ℝ) ^ 2 := by
    have hs := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (b - 1))
    rw [hsub] at hs ⊢
    nlinarith only [hs, hq', mul_le_mul_of_nonneg_left hn1 hn0.le]
  exact le_of_mul_le_mul_right
    (hlow.trans ((mul_le_mul_of_nonneg_left hgb.le (by norm_num : (0 : ℝ) ≤ 2)).trans hup))
    (pow_pos hn0 2)

end StrictRecord

end DFA
