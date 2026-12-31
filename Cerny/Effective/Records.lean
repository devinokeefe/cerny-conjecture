module

public import Cerny.Main

/-!
# Records at one size

A slow automaton gives a strict record of comparable size. This is the finite content of
O'Keefe's `Cerny.arbitrarily_large_strict_records`, with the size relation made explicit:
the record has `m` states with `n^2 ≤ m^3`.

His lemmas `Cerny.large_connected_excess`, `DFA.exists_strict_record` and
`DFA.resetThreshold_le_cube` are finite with visible constants and are used directly.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

/-- A slow automaton on `n` states gives a strict record on `m ≥ n^{2/3}` states. -/
theorem record_step {α : Type u} [Fintype α] {n : ℕ} (A : DFA α (Fin n))
    (hs : A.Synchronizing) {ε : ℝ} (hε : 0 < ε) (hn : 4 ≤ ε * n)
    (ht : ε * (n : ℝ) ^ 3 < A.resetThreshold) :
    ∃ (m : ℕ) (γ : Type u) (_ : Fintype γ) (C : DFA γ (Fin m)),
      (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 ∧ C.StrictRecord (ε / 2) ∧
        ε / 2 * (m : ℝ) ^ 3 ≤ C.resetThreshold := by
  have hζ : 0 < ε / 2 := by positivity
  have hbase : 2 ≤ ε / 2 * (n : ℝ) := by linarith
  have ht' : 2 * (ε / 2) * (n : ℝ) ^ 3 < A.resetThreshold := by
    rw [show 2 * (ε / 2) = ε by ring]; exact ht
  obtain ⟨j, B, hc, hb, hex⟩ := large_connected_excess A hs hζ hbase ht'
  obtain ⟨m, γ, hγ, C, hr, hbound⟩ := B.exists_strict_record hc hb hex
  -- the record's threshold is at most m^3 and exceeds its excess, which is at least n^2
  have hcube : (C.resetThreshold : ℝ) ≤ (m : ℝ) ^ 3 := by
    exact_mod_cast C.resetThreshold_le_cube hr.sync
  unfold DFA.recordExcess at hbound
  have hm0 : 0 ≤ ε / 2 * (m : ℝ) ^ 3 := by positivity
  have hn2 : 0 ≤ (n : ℝ) ^ 2 := by positivity
  exact ⟨m, γ, hγ, C, by linarith, hr, by linarith⟩

end Cerny.Effective
