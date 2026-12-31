module

public import Cerny.IntegerWordBound
public import Cerny.RecordsStrict
public import Cerny.RecordsWording
public import Cerny.Targets
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Data.List.OfFn

/-!
# The extremal reset threshold

The manuscript takes a maximum over all finite alphabets, with no bound
on their sizes. We index alphabets by natural numbers to define a single
function on ℕ. The positions of a shortest reset word suffice to realize
the same threshold on such an alphabet. The pair bound supplies a finite
search interval for the maximum, without using the subcubic theorem.
We prove the equivalences with the extremal function and with an
integer-only formulation before proving the bound itself.
-/

@[expose] public section

open Asymptotics Filter

namespace Cerny

universe u

/-- A threshold attained on an alphabet of some finite size. -/
def Attained (n t : ℕ) : Prop :=
  ∃ (k : ℕ) (A : DFA (Fin k) (Fin n)), A.Synchronizing ∧ A.resetThreshold = t

/-- Restrict to the positions of a shortest reset word. Every word over
these positions maps back to a word of the same length. This proves
equality of thresholds even when the original alphabet is infinite. -/
theorem attained_of_synchronizing {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    (hs : A.Synchronizing) : Attained n A.resetThreshold := by
  obtain ⟨w, hw, he⟩ := A.exists_shortest_reset hs
  let B := A.comap w.get
  have hb : B.IsReset (List.ofFn id) := by
    intro x y
    simpa only [B, DFA.evalFrom_comap, List.map_ofFn, Function.comp_id, List.ofFn_get]
      using hw x y
  refine ⟨w.length, B, ⟨_, hb⟩, le_antisymm ?_ ?_⟩
  · simpa only [List.length_ofFn, he] using B.resetThreshold_le hb
  · obtain ⟨v, hv, hvlen⟩ := B.exists_shortest_reset ⟨_, hb⟩
    have h : A.IsReset (v.map w.get) := by
      intro x y
      simpa only [B, DFA.evalFrom_comap] using hv x y
    simpa only [List.length_map, hvlen] using A.resetThreshold_le h

open scoped Classical in
/-- The largest reset threshold on n states, denoted by Rₙ in the paper.
We set R₀ = 0. The bound n³ comes from merging pairs one at a time. -/
noncomputable def maxResetThreshold (n : ℕ) : ℕ :=
  Nat.findGreatest (Attained n) (n ^ 3)

@[simp] theorem maxResetThreshold_zero : maxResetThreshold 0 = 0 := by
  simp [maxResetThreshold]

/-- For every positive size the maximum is achieved by a synchronizing DFA. -/
theorem maxResetThreshold_attained {n : ℕ} (hn : 0 < n) :
    ∃ (k : ℕ) (A : DFA (Fin k) (Fin n)), A.Synchronizing ∧
      A.resetThreshold = maxResetThreshold n := by
  classical
  let q : Fin n := ⟨0, hn⟩
  let A : DFA (Fin 1) (Fin n) := ⟨fun _ _ => q, q, ∅⟩
  have hs : A.Synchronizing := ⟨[0], fun _ _ => rfl⟩
  exact Nat.findGreatest_spec (P := Attained n) (A.resetThreshold_le_cube hs)
    (attained_of_synchronizing hs)

/-- The maximum bounds every synchronizing automaton on these states,
regardless of the type or size of its alphabet. -/
theorem resetThreshold_le_max {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    (hs : A.Synchronizing) : A.resetThreshold ≤ maxResetThreshold n := by
  classical
  by_contra! hlt
  exact Nat.findGreatest_is_greatest hlt (A.resetThreshold_le_cube hs)
    (attained_of_synchronizing hs)

/-- The uniform quantifier order of Theorem 1.1 is equivalent to the
little-o statement for the maximum. This equivalence is independent
of the proof that either bound holds. -/
theorem uniformSubcubic_iff_max :
    UniformSubcubic.{0} ↔
      (fun n : ℕ => (maxResetThreshold n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 3) := by
  rw [isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hp
    obtain ⟨k, A, hs, he⟩ := maxResetThreshold_attained hp
    simpa only [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3),
      Real.norm_natCast, he] using hN n hn (Fin k) A hs
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h hε)
    refine ⟨N, fun n hn _ _ A hs => (Nat.cast_le.mpr (resetThreshold_le_max hs)).trans ?_⟩
    simpa only [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3),
      Real.norm_natCast] using hN n hn

/-- The statement in Cerny.IntegerWordBound uses only Lean core. Every
positive real tolerance can be replaced by the reciprocal of an integer.
The reverse direction uses the reduction to a numbered finite alphabet. -/
theorem uniformSubcubic_iff_integerWordBound :
    UniformSubcubic.{0} ↔ IntegerWordBound := by
  constructor
  · intro h d hd
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    obtain ⟨N, hN⟩ := uniformSubcubic_iff_reset_word.mp h _ (inv_pos.mpr hd')
    refine ⟨N, ?_⟩
    rintro n hn k δ ⟨r, z, hr⟩
    let A : DFA (Fin k) (Fin n) := ⟨δ, z, ∅⟩
    have hs : A.Synchronizing := ⟨r, fun i j => (hr i).trans (hr j).symm⟩
    obtain ⟨w, hw, hl⟩ := hN n hn (Fin k) A hs
    refine ⟨w, ?_, w.foldl δ z, fun x => hw x z⟩
    exact_mod_cast (le_inv_mul_iff₀ hd').mp hl
  · intro h ε hε
    obtain ⟨d, hd⟩ := exists_nat_gt (ε⁻¹)
    have hd' : 0 < (d : ℝ) := (inv_pos.mpr hε).trans hd
    have hi : (d : ℝ)⁻¹ ≤ ε := ((inv_lt_comm₀ hd' hε).mpr hd).le
    obtain ⟨N, hN⟩ := h d (Nat.cast_pos.mp hd')
    refine ⟨N, ?_⟩
    intro n hn ι _ A hs
    obtain ⟨k, B, ⟨r, hr⟩, he⟩ := attained_of_synchronizing hs
    obtain ⟨w, hw, z, hz⟩ := hN n hn k B.step
      ⟨r, B.evalFrom B.start r, fun x => hr x B.start⟩
    have hreset : B.IsReset w := fun x y => (hz x).trans (hz y).symm
    have hlen : (d : ℝ) * w.length ≤ (n : ℝ) ^ 3 := by exact_mod_cast hw
    rw [← he]
    exact (Nat.cast_le.mpr (B.resetThreshold_le hreset)).trans
      (((le_inv_mul_iff₀ hd').mpr hlen).trans (mul_le_mul_of_nonneg_right hi (by positivity)))

end Cerny
