module

public import Cerny.RecordsStrict
public import Cerny.RecordsPrice
public import Cerny.Targets
public import Mathlib.Tactic.Choose

/-!
# Part 1.2. Extracting a sequence of strict records

Starting with the exact negation of the unrestricted uniform bound, we
construct strict records of unbounded size. The chosen records have both
lower bounds in Sequence.RecordBounds. The excess is nonnegative from the
first index. The congruence bound needs only the explicit size threshold
in DFA.StrictRecord.largeCongruences.
-/

@[expose] public section

open Filter

namespace Cerny

universe u

theorem unbounded_obstruction (h : ¬ UniformSubcubic.{u}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ (α : Type u) (_ : Fintype α) (A : DFA α (Fin n)),
        A.Synchronizing ∧ ε * (n : ℝ) ^ 3 < A.resetThreshold := by
  classical
  simpa only [UniformSubcubic, not_forall, not_exists, not_le, exists_prop] using h

/-- A large reset threshold gives a large excess at some strongly connected
automaton, without a lower bound assumed on the size of its sink component. -/
theorem large_connected_excess {α : Type u} {n : ℕ} (A : DFA α (Fin n))
    (hs : A.Synchronizing) {ζ : ℝ} (hζ : 0 < ζ) (hn : 2 ≤ ζ * (n : ℝ))
    (ht : 2 * ζ * (n : ℝ) ^ 3 < A.resetThreshold) :
    ∃ j : ℕ, ∃ B : DFA α (Fin j), B.StronglyConnected ∧ B.Synchronizing ∧
      (n : ℝ) ^ 2 ≤ B.recordExcess ζ := by
  obtain ⟨j, hj, B, hc, hb, hbound⟩ := A.exists_strong_reduction hs
  rw [Fintype.card_fin] at hj hbound
  refine ⟨j, B, hc, hb, ?_⟩
  have hupper : (A.resetThreshold : ℝ) ≤ (n : ℝ) * n + B.resetThreshold := by
    exact_mod_cast hbound.trans (Nat.add_le_add (Nat.mul_le_mul_left n (Nat.sub_le n 1)) le_rfl)
  have hj' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj' 3) hζ.le
  have hq := mul_le_mul_of_nonneg_right hn (sq_nonneg (n : ℝ))
  unfold DFA.recordExcess
  linarith only [hp, hq, ht, hupper]

theorem arbitrarily_large_strict_records (h : ¬ UniformSubcubic.{u}) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ i : ℕ, ∃ m : ℕ, ∃ (γ : Type u) (_ : Fintype γ)
      (C : DFA γ (Fin m)), i ≤ m ∧ C.StrictRecord ζ ∧
        ζ * (m : ℝ) ^ 3 ≤ (C.resetThreshold : ℝ) := by
  obtain ⟨ε, hε, hf⟩ := unbounded_obstruction h
  let ζ := ε / 2
  have hζ : 0 < ζ := half_pos hε
  refine ⟨ζ, hζ, ?_⟩
  intro i
  obtain ⟨N, hn⟩ := exists_nat_gt (2 / ζ)
  obtain ⟨n, hn', α, hα, A, hs, ht⟩ := hf (max N (i ^ 3 + 1))
  have hbase : 2 ≤ ζ * (n : ℝ) := by
    have hle : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn'
    rw [mul_comm]
    exact ((div_lt_iff₀ hζ).mp (hn.trans_le hle)).le
  have ht' : 2 * ζ * (n : ℝ) ^ 3 < A.resetThreshold := by
    rw [show 2 * ζ = ε by unfold ζ; linarith]
    exact ht
  obtain ⟨j, B, hc, hb, hex⟩ := large_connected_excess A hs hζ hbase ht'
  let _ : Fintype α := hα
  obtain ⟨m, γ, hγ, C, hr, hbound⟩ := B.exists_strict_record hc hb hex
  have hzero : 0 ≤ ζ * (m : ℝ) ^ 3 := mul_nonneg hζ.le (pow_nonneg (Nat.cast_nonneg _) _)
  have hcube : (C.resetThreshold : ℝ) ≤ (m : ℝ) ^ 3 := by
    exact_mod_cast C.resetThreshold_le_cube hr.sync
  unfold DFA.recordExcess at hbound
  have him : i ≤ m := by
    have hi : (i : ℝ) ^ 3 + 1 ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hn'
    by_contra! hlt
    have hm : (m : ℝ) ≤ i := by exact_mod_cast hlt.le
    have hm3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3
    nlinarith only [hi, hm3, hcube, hbound, hzero, sq_nonneg ((n : ℝ) - 1/2)]
  exact ⟨m, γ, hγ, C, him, hr, by linarith only [hbound, sq_nonneg (n : ℝ)]⟩

theorem strict_record_sequence (h : ¬ UniformSubcubic.{u}) :
    ∃ S : Sequence.{u}, ∃ ζ : ℝ, 0 < ζ ∧ (∀ i, (S.A i).StrictRecord ζ ∧
      ζ * (S.n i : ℝ) ^ 3 ≤ ((S.A i).resetThreshold : ℝ)) ∧ S.RecordBounds := by
  obtain ⟨ζ, hζ, hall⟩ := arbitrarily_large_strict_records h
  choose m γ hfinite C hC using hall
  have hgrows : Tendsto m atTop atTop := tendsto_atTop_mono (fun i => (hC i).1) tendsto_id
  let S : Sequence.{u} := ⟨m, γ, hfinite, C, hgrows⟩
  refine ⟨S, ζ, hζ, fun i => (hC i).2, ζ, ζ, hζ, hζ, ?_⟩
  obtain ⟨N, hn⟩ := exists_nat_gt (1 / ζ)
  filter_upwards [hgrows.eventually (eventually_ge_atTop N)] with i hi
  let _ : Fintype (γ i) := hfinite i
  have h1 : 1 ≤ ζ * (m i : ℝ) := by
    have hle : (N : ℝ) ≤ m i := by exact_mod_cast hi
    rw [mul_comm]
    exact ((div_lt_iff₀ hζ).mp (hn.trans_le hle)).le
  have hrec := (hC i).2.1
  exact ⟨hrec.connected, hrec.sync, hrec.largeCongruences hζ h1, (hC i).2.2⟩

theorem record_bounds_of_not_uniform (h : ¬ UniformSubcubic.{u}) :
    ∃ S : Sequence.{u}, S.RecordBounds := by
  obtain ⟨S, _, _, _, hb⟩ := strict_record_sequence h
  exact ⟨S, hb⟩

end Cerny
