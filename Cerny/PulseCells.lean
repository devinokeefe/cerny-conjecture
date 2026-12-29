module

public import Cerny.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# G, marker rank (12)–(13). Partition counts

A partition is encoded by a color function. All cells are formed
inside the same chart. The split of a set is the number of sites on
the smaller side of each cell cut.
-/

@[expose] public section

namespace Cerny.Pulse

open Finset

variable {σ κ : Type*} [DecidableEq σ] [DecidableEq κ]
    {Y H J : Finset σ} (f : σ → κ)

def part (Y : Finset σ) (f : σ → κ) (i : κ) : Finset σ :=
  Y.filter fun x => f x = i

def minor (C H : Finset σ) : ℕ :=
  min (C ∩ H).card (C \ H).card

def cuts (Y : Finset σ) (f : σ → κ) (H : Finset σ) : ℕ :=
  ∑ i ∈ Y.image f, minor (part Y f i) H

def small (Y : Finset σ) (f : σ → κ) (l : ℕ) : Finset σ :=
  Y.filter fun x => (part Y f (f x)).card < l

def saturated (Y : Finset σ) (f : σ → κ) (H : Finset σ) : Finset σ :=
  Y.filter fun x => (part Y f (f x)).card < 4*(part Y f (f x) \ H).card

def bad (Y : Finset σ) (f : σ → κ) (H : Finset σ) (d : ℕ) : Finset σ :=
  small Y f (8*d) ∪ saturated Y f H

theorem part_card_sum (hJ : J ⊆ Y) :
    ∑ i ∈ Y.image f, (part Y f i ∩ J).card = J.card := by
  have h (i) : part Y f i ∩ J = J.filter (fun x => f x = i) := by
    ext x
    simp only [mem_inter, part, mem_filter]
    exact ⟨fun ⟨a,b⟩ => ⟨b,a.2⟩, fun ⟨a,b⟩ => ⟨⟨hJ a,b⟩,a⟩⟩
  simp_rw [h]
  exact (card_eq_sum_card_fiberwise (f := f)
    (fun _ hx => mem_image_of_mem _ (hJ hx))).symm

theorem holes_card_sum (Y H : Finset σ) :
    ∑ i ∈ Y.image f, (part Y f i \ H).card = (Y \ H).card := by
  have h (i) : part Y f i \ H = part Y f i ∩ (Y \ H) := by
    ext x
    simp only [mem_sdiff, mem_inter, part, mem_filter]
    tauto
  simp_rw [h]
  exact part_card_sum f sdiff_subset

theorem saturated_card (Y H : Finset σ) :
    (saturated Y f H).card ≤ 4*(Y \ H).card := by
  have hs : saturated Y f H ⊆ Y := filter_subset _ _
  rw [← part_card_sum f hs, ← holes_card_sum f Y H, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : (part Y f i ∩ saturated Y f H).Nonempty
  · obtain ⟨x,hx⟩ := hi
    obtain ⟨hxi, hx'⟩ := mem_inter.mp hx
    have h := (mem_filter.mp hx').2
    rw [(mem_filter.mp hxi).2] at h
    exact (card_le_card inter_subset_left).trans h.le
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hi)).le.trans (Nat.zero_le _)

theorem bad_card (Y H : Finset σ) (d : ℕ) :
    (bad Y f H d).card ≤ (small Y f (8*d)).card + 4*(Y \ H).card :=
  (card_union_le _ _).trans (Nat.add_le_add_left (saturated_card f Y H) _)

end Cerny.Pulse
