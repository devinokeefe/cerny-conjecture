module

public import Cerny.PhaseStatLimit
public import Cerny.PhaseStatPositive
public import Mathlib.Tactic.Choose

/-!
# S2. One price and one list for all chart observations
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny.Stat.Family

universe u

attribute [local instance] Sequence.finite

variable {S : Sequence.{u}} {α δ x : ℝ} {F : Family S α δ x}

theorem replay_cost (F : Family S α δ x) {L : (i : ℕ) → List (List (S.Letter i))}
    (ht : S.Subcubic (fun i => charge (F.chart i).b (L i))) (C : ℝ) :
    Tendsto (fun i => C / (S.n i : ℝ) ^ 2 *
      (((F.chart i).b : ℝ) + charge (F.chart i).b (L i)) / S.n i) atTop (𝓝 0) := by
  have h := F.cost.add ht
  unfold Sequence.Subcubic at h
  have hz := h.const_mul C
  rw [mul_zero] at hz
  apply hz.congr'
  filter_upwards with i
  rw [Nat.cast_add]
  have hn := S.real_size_pos i
  field_simp

/-- S2.26. No further subsequence is needed once the statistical cubic
profile is available. The fixed multiplier is positive and the same
optimizers satisfy both limiting estimates. -/
theorem Profile.certificate (P : F.Profile) :
    ∃ C : ℝ, ∃ L : (i : ℕ) → List (List (S.Letter i)), Certificate F C P.terminal L := by
  have hpos := P.terminal_pos
  have hlt : 128 / 129 * P.terminal < P.terminal := by linarith
  obtain ⟨j, hj⟩ := (P.tendsto_terminal.eventually (lt_mem_nhds hlt)).exists
  have hj' : 128 * (P.terminal - P.cubic j) < P.cubic j := by linarith only [hj]
  have hc := one_le_fixedMultiplier j
  have he (i : ℕ) :
      ∃ L, (F.chart i).f.program.Optimal (fixedMultiplier j / (S.n i : ℝ) ^ 2) L :=
    (F.chart i).f.program.exists_optimal
      (div_pos (by linarith only [hc]) (sq_pos_of_pos (S.real_size_pos i)))
  choose L hL using he
  have hsub := P.fixed_subcubic hj' hL
  exact ⟨_, L, hc, hpos, hL, hsub, P.fixed_density hc hL hsub, F.replay_cost hsub _⟩

/-- S2.27. Every family of full charts admits a statistical certificate
on a strictly increasing subsequence. -/
theorem exists_certificate (F : Family S α δ x) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, ∃ C y : ℝ,
      ∃ L : (i : ℕ) → List (List ((S.subseq φ hφ).Letter i)),
        Certificate (F.subseq φ hφ) C y L := by
  obtain ⟨φ, hφ, ⟨P⟩⟩ := F.exists_profile
  obtain ⟨C, L, hc⟩ := P.certificate
  exact ⟨φ, hφ, C, P.terminal, L, hc⟩

end Cerny.Stat.Family
