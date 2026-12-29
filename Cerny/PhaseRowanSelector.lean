module

public import Cerny.PhaseRowanSpan

/-!
# Rowan. Deterministic selector and a finite array of integer readings
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat
open scoped Classical

variable {n C B a k K : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y V T : Finset (Fin n)} {p : Fin n → ℝ} {G : Draw ι}
    {w : List ι} {α b p₀ ρ R δ : ℝ} {Ω : Type*} [Fintype Ω]

theorem read_bound (A : DFA ι (Fin n)) (Z : Fin n → ℕ) (w : List ι) (x : Fin n) :
    read A w Z x ≤ ∑ y, Z y := by
  apply Finset.sum_le_sum
  intro y _
  split
  · exact le_rfl
  · exact Nat.zero_le _

namespace Readout

variable [Finite ι] (z : Readout A Y V p G w T C B k K α b p₀ ρ R)

include z

/-- R4.3. Freeze one prefix after selecting a basis of reliable readings.
The prefix and all columns are fixed across the whole prior. -/
theorem selector {d : FiniteLaw Ω} {Z : Ω → Fin n → ℕ}
    {q : FiniteLaw (Words ι a)} (hδ : 0 ≤ δ)
    (hp : (readingGame A G w T d Z k).Passes B δ
      (fun t i => live A T (t ++ G.word i ++ w) K) q) :
    ∃ (s : List ι) (_ : s.length ≤ a) (I : Type) (_ : Fintype I) (f : Ω → I → ℕ),
      Fintype.card I ≤ n ∧
      (∀ i t, f i t ≤ ∑ y, Z i y) ∧
      (∑ t, d.prob (fun i => f i t ≠ k)) ≤ 2 * δ * n ∧
      ∀ i j, f i = f j → ∀ t : List ι, A.fullImage t ⊆ Y → ∀ y ∈ Y, y ∉ V →
        A.pushRow (s ++ t) (castRow (Z i)) y =
          A.pushRow (s ++ t) (castRow (Z j)) y := by
  obtain ⟨J, hJ, hc, hspan⟩ := column_basis (Reliable A d Z k q δ)
  have hh (x : ↥J) : ∃ (v : List ι) (y : Fin n), column A v y = x.val ∧
      q.mean (fun z => d.prob (fun j => read A (z.val ++ v) (Z j) y ≠ k)) ≤ 2 * δ :=
    hJ x.property
  choose v y hcol hcost using hh
  let f := fun (s : Words ι a) (i : Ω) (t : ↥J) => read A (s.val ++ v t) (Z i) (y t)
  let g := fun (t : ↥J) (s : Words ι a) => d.prob (fun i => f s i t ≠ k)
  obtain ⟨s, hs⟩ := q.exists_le_mean (fun s => ∑ t, g t s)
  have hcard : Fintype.card (↥J) ≤ n := by simpa using hc
  refine ⟨s.val, s.property, ↥J, inferInstance, f s, hcard,
    fun _ _ => read_bound _ _ _ _, ?_, ?_⟩
  · apply hs.trans
    rw [q.mean_sum Finset.univ g]
    apply (Finset.sum_le_sum (s := Finset.univ) (fun t _ => hcost t)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)
  intro i j hij t ht x hx hn
  let r := A.pushRow s.val (castRow (Z i)) - A.pushRow s.val (castRow (Z j))
  have hzero (c : Reading n) (hc : c ∈ J) : c r = 0 := by
    let k' : ↥J := ⟨c, hc⟩
    have hrep : column A (v k') (y k') = c := hcol k'
    rw [← hrep, column_apply]
    unfold r
    rw [map_sub, Pi.sub_apply, ← A.pushRow_append, ← A.pushRow_append,
      ← read_eq, ← read_eq]
    exact sub_eq_zero.mpr (congrArg Nat.cast (congrFun hij k'))
  have hu := z.reliable_recovery hp r (hspan r hzero) t ht x hx hn
  unfold r at hu
  rw [map_sub, Pi.sub_apply, ← A.pushRow_append, ← A.pushRow_append] at hu
  exact sub_eq_zero.mp hu

end Readout

end Cerny.Rowan
