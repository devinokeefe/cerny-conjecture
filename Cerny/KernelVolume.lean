module

public import Cerny.KernelSpace
public import Cerny.PulseSequenceTransport

/-!
# Evaluations. One return almost preserves the logarithmic potential

The class of an output determines the class of its unique input. This
only supplies a reverse implication. The estimate below bounds the
average error in the forward direction.
-/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

open Real Pulse Pulse.Sequential

theorem log_count {a b n : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : b ≤ a) (hn : a ≤ n) :
    a*log a ≤ b*log b + (a-b)*(log n+1) := by
  have ht : b*(log a - log b) ≤ a-b := by
    by_cases he : b = 0
    · rw [he,zero_mul,sub_zero]
      exact ha.le
    have hv := log_le_sub_one_of_pos (div_pos ha (lt_of_le_of_ne hb (Ne.symm he)))
    rw [log_div ha.ne' he] at hv
    have h := mul_le_mul_of_nonneg_left hv hb
    rw [mul_sub b (a/b), mul_div_cancel₀ _ he,mul_one] at h
    exact h
  have hh := mul_le_mul_of_nonneg_left (log_le_log ha hn) (sub_nonneg.mpr h)
  linarith only [ht,hh]

variable {κ : Type*} [DecidableEq κ]

theorem volume_classes (f : Fin n → κ) (hx : X ⊆ Y) :
    volume X f = ∑ i ∈ Y.image f, ((part X f i).card:ℝ)*log ((part X f i).card:ℝ) := by
  have hm : (X : Set (Fin n)).MapsTo f ↑(Y.image f) := fun _ h => mem_image_of_mem _ (hx h)
  rw [volume,← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro i _
  change (∑ x ∈ part X f i, log ((part X f (f x)).card:ℝ)) = _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])

theorem volume_keep (f : Fin n → κ) (hx : X ⊆ Y) :
    volume Y f ≤ volume X f + ((Y \ X).card:ℝ) * (log n+1) := by
  have hh (i) (hi : i ∈ Y.image f) :
      ((part Y f i).card:ℝ)*log ((part Y f i).card:ℝ) ≤
      ((part X f i).card:ℝ)*log ((part X f i).card:ℝ) +
        ((part Y f i \ X).card:ℝ) * (log n+1) := by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hi
    have hs : part X f (f x) ⊆ part Y f (f x) := filter_subset_filter _ hx
    have he : part Y f (f x) \ X = part Y f (f x) \ part X f (f x) := by
      ext i
      simp only [part,mem_sdiff,mem_filter]
      tauto
    rw [he, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
    exact log_count (Nat.cast_pos.mpr (part_positive hx' f)) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (card_le_card hs))
      (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _)))
  have hf := sum_le_sum hh
  rw [sum_add_distrib,← sum_mul, ← Nat.cast_sum, holes_card_sum] at hf
  rw [volume_classes f (Subset.refl Y),volume_classes f hx]
  exact hf

end Cerny.Kernel
