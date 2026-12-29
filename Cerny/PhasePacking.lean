module

public import Cerny.PhaseCode
public import Cerny.PhaseBenchmark
public import Mathlib.Data.Fintype.EquivFin

/-!
# B.2. Integer record packing

Every tested cell count belongs to {0,...,n}. Inject the test indices
into n slots and fill unused slots with ones. Decoding recovers every
tested integer, and padding costs exactly zero.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset

variable {n : ℕ} {I R Y : Type*}

/-- Test count on an indexed family of origins. -/
def digit [Fintype R] [DecidableEq Y] (hr : Fintype.card R ≤ n) (f : R → Y) (y : Y) :
    Fin (n + 1) :=
  ⟨(univ.filter fun r => f r = y).card, Nat.lt_succ_of_le (card_le_univ _ |>.trans hr)⟩

lemma digit_real [Fintype R] [DecidableEq Y] (hr : Fintype.card R ≤ n)
    (f : R → Y) (y : Y) : ((digit hr f y).val : ℝ) = hits f y := by
  let S := univ.filter fun r => f r = y
  calc
    _ = ∑ _ ∈ S, (1 : ℝ) := by simp [digit, S]
    _ = _ := by
      unfold S hits
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      by_cases h : f r = y <;> simp [flag, h]

def pack (hn : 0 < n) (e : I ↪ Fin n) (z : I → Fin (n + 1)) : Record n :=
  Function.extend e z (fun _ => ⟨1, Nat.succ_lt_succ hn⟩)

@[simp] lemma pack_get (hn : 0 < n) (e : I ↪ Fin n) (z : I → Fin (n + 1)) (i : I) :
    pack hn e z (e i) = z i :=
  e.injective.extend_apply _ _ _

lemma pack_injective (hn : 0 < n) (e : I ↪ Fin n) :
    Function.Injective (pack hn e) := by
  intro z z' h
  funext i
  simpa using congrFun h (e i)

/-- B.2.59. Packing preserves the full integer square loss. -/
theorem pack_loss [Fintype I] (hn : 0 < n) (e : I ↪ Fin n) (z : I → Fin (n + 1)) :
    recordLoss (pack hn e z) = ∑ i, ((z i).val - 1 : ℝ) ^ 2 := by
  unfold recordLoss
  let S := univ.image e
  calc
    _ = ∑ j ∈ S, ((pack hn e z j).val - 1 : ℝ) ^ 2 := by
      symm
      apply sum_subset (subset_univ S)
      intro j _ hj
      have h : ¬ ∃ i, e i = j := by simpa [S] using hj
      unfold pack
      rw [Function.extend_apply' _ _ _ h]
      simp
    _ = _ := by
      unfold S
      rw [sum_image e.injective.injOn]
      simp

/-- B.2.60. Each packed coordinate can be indexed by an arbitrary test set
of size at most n. -/
theorem index_embedding (S : Finset I) (h : S.card ≤ n) : Nonempty (S ↪ Fin n) :=
  Function.Embedding.nonempty_of_card_le (by simpa using h)

end Cerny.Phase
