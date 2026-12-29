module

public import Cerny.PulseCells
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity

/-!
# G, marker rank (13). Logarithmic potential for a list of masks

The smaller half of each split contributes at least log 2 to the
decrease of the mean log size, multiplied by the number of sites.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Finset Real

variable {σ κ γ : Type*} [DecidableEq σ] [DecidableEq κ] [DecidableEq γ]
    {Y H : Finset σ} {f : σ → κ} {g : σ → γ}

def volume (Y : Finset σ) (f : σ → κ) : ℝ :=
  ∑ x ∈ Y, log ((part Y f (f x)).card : ℝ)

omit [DecidableEq σ] in
theorem part_positive {x : σ} (hx : x ∈ Y) (f : σ → κ) :
    0 < (part Y f (f x)).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩

omit [DecidableEq σ] in
theorem volume_nonneg (Y : Finset σ) (f : σ → κ) : 0 ≤ volume Y f := by
  apply sum_nonneg
  intro x hx
  exact log_nonneg (by exact_mod_cast (show 1 ≤ (part Y f (f x)).card from part_positive hx f))

omit [DecidableEq σ] in
theorem volume_upper (Y : Finset σ) (f : σ → κ) :
    volume Y f ≤ Y.card * log Y.card := by
  rw [volume, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  exact log_le_log (Nat.cast_pos.mpr (part_positive hx f))
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

def smaller (C H : Finset σ) :=
  if (C ∩ H).card ≤ (C \ H).card then C ∩ H else C \ H

theorem smaller_card (C H : Finset σ) : (smaller C H).card = minor C H := by
  unfold smaller minor
  split <;> omega

theorem smaller_subset (C H : Finset σ) : smaller C H ⊆ C := by
  unfold smaller
  split
  · exact inter_subset_left
  · exact sdiff_subset

theorem same_part (h : ∀ x y, g x = g y → f x = f y ∧ (x ∈ H ↔ y ∈ H))
    {i : κ} {x : σ} (hx : x ∈ part Y f i) :
    part Y g (g x) ⊆ part Y f i ∧ (x ∈ smaller (part Y f i) H →
      2 * (part Y g (g x)).card ≤ (part Y f i).card) := by
  have hs : part Y g (g x) ⊆ part Y f i := by
    intro y hy
    obtain ⟨hy', he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy', ((h y x he).1.trans (mem_filter.mp hx).2)⟩
  refine ⟨hs, ?_⟩
  intro hm
  let C := part Y f i
  have hp : part Y g (g x) ⊆ smaller C H := by
    intro y hy
    have hh := (h y x (mem_filter.mp hy).2).2
    have hj : y ∈ C := hs hy
    change x ∈ smaller C H at hm
    unfold smaller at hm ⊢
    by_cases hc : (C ∩ H).card ≤ (C \ H).card
    · rw [ite_eq_left hc] at hm ⊢
      exact mem_inter.mpr ⟨hj, hh.mpr (mem_inter.mp hm).2⟩
    · rw [ite_eq_right hc] at hm ⊢
      exact mem_sdiff.mpr ⟨hj, fun hy' => (mem_sdiff.mp hm).2 (hh.mp hy')⟩
  have hle := card_le_card hp
  rw [smaller_card, minor] at hle
  change 2 * (part Y g (g x)).card ≤ C.card
  have := card_inter_add_card_sdiff C H
  omega

theorem part_potential (Y : Finset σ) (i : κ)
    (h : ∀ x y, g x = g y → f x = f y ∧ (x ∈ H ↔ y ∈ H)) :
    ∑ x ∈ part Y f i, log ((part Y g (g x)).card : ℝ) +
      (minor (part Y f i) H:ℝ)*log 2 ≤
    ∑ x ∈ part Y f i, log ((part Y f (f x)).card : ℝ) := by
  let C := part Y f i
  let M := smaller C H
  have hs : M ⊆ C := smaller_subset _ _
  have he : (minor C H:ℝ) * log 2 = ∑ x ∈ C, if x ∈ M then log 2 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const,
      nsmul_eq_mul, ← smaller_card]
  rw [he, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  obtain ⟨hs', h₂⟩ := same_part h hx
  have hp : 0 < ((part Y g (g x)).card:ℝ) :=
    Nat.cast_pos.mpr (part_positive (mem_filter.mp hx).1 g)
  rw [(mem_filter.mp hx).2]
  by_cases hm : x ∈ M
  · rw [ite_eq_left hm, add_comm, ← log_mul (by norm_num) hp.ne']
    exact log_le_log (by positivity) (by exact_mod_cast h₂ hm)
  · rw [ite_eq_right hm, add_zero]
    exact log_le_log hp (Nat.cast_le.mpr (card_le_card hs'))

theorem volume_drop (Y : Finset σ)
    (h : ∀ x y, g x = g y → f x = f y ∧ (x ∈ H ↔ y ∈ H)) :
    volume Y g + (cuts Y f H:ℝ)*log 2 ≤ volume Y f := by
  have hi := sum_le_sum (s := Y.image f) fun i _ => part_potential Y i h
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum] at hi
  have hf : (Y : Set σ).MapsTo f ↑(Y.image f) := fun _ => mem_image_of_mem _
  unfold part at hi
  rw [sum_fiberwise_of_maps_to hf, sum_fiberwise_of_maps_to hf] at hi
  exact hi

end Cerny.Pulse
