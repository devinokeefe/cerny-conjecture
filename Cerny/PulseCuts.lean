module

public import Cerny.PulseCells

/-!
# G, marker rank (12)–(13). Deterministic split increments

A fresh pulse deletes at most 2d sites. A cell of size ≥8d with
at most a quarter of its entries missing before the pulse still
has a majority present afterwards. Every deletion there increases
the split by one. Elsewhere the split can decrease by at most one
per deletion.
-/

@[expose] public section

namespace Cerny.Pulse

open Finset

variable {σ κ : Type*} [DecidableEq σ] [DecidableEq κ]
    {Y H K : Finset σ} {d : ℕ}

theorem cut_diff (C : Finset σ) (hk : K ⊆ H) :
    (C ∩ (H \ K)).card + (C ∩ K).card = (C ∩ H).card := by
  have he : C ∩ (H \ K) = (C ∩ H) \ (C ∩ K) := by
    ext x
    simp only [mem_inter, mem_sdiff]
    tauto
  rw [he]
  exact card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl C) hk)

theorem minor_loss (C : Finset σ) (hk : K ⊆ H) :
    minor C H ≤ minor C K + (C ∩ (H \ K)).card := by
  unfold minor
  have h := cut_diff C hk
  have h₁ := card_sdiff_add_card_inter C H
  have h₂ := card_sdiff_add_card_inter C K
  omega

theorem minor_step (f : σ → κ) (hk : K ⊆ H) (hl : (H \ K).card ≤ 2*d)
    (i : κ) :
    minor (part Y f i) H +
      2 * (part Y f i ∩ ((H \ K) \ bad Y f H d)).card ≤
    minor (part Y f i) K + (part Y f i ∩ (H \ K)).card := by
  by_cases he : (part Y f i ∩ ((H \ K) \ bad Y f H d)).Nonempty
  · obtain ⟨x, hx⟩ := he
    obtain ⟨h₀, h₁⟩ := mem_inter.mp hx
    obtain ⟨hy, hi⟩ := mem_filter.mp h₀
    have hg := (mem_sdiff.mp h₁).2
    simp only [bad, mem_union, small, saturated, mem_filter, hi, hy, true_and, not_or,
      not_lt] at hg
    have h₂ := cut_diff (part Y f i) hk
    have h₃ := card_sdiff_add_card_inter (part Y f i) H
    have h₄ := card_sdiff_add_card_inter (part Y f i) K
    have h₅ : (part Y f i ∩ ((H \ K) \ bad Y f H d)).card ≤
        (part Y f i ∩ (H \ K)).card :=
      card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
    have h₆ : (part Y f i ∩ (H \ K)).card ≤ 2*d :=
      (card_le_card inter_subset_right).trans hl
    unfold minor
    omega
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, mul_zero, add_zero]
    exact minor_loss _ hk

theorem cuts_step (f : σ → κ) (hh : H ⊆ Y) (hk : K ⊆ H) (hl : (H \ K).card ≤ 2*d) :
    cuts Y f H + 2 * ((H \ K) \ bad Y f H d).card ≤ cuts Y f K + (H \ K).card := by
  have hb : H \ K ⊆ Y := sdiff_subset.trans hh
  have he : (H \ K) \ bad Y f H d ⊆ Y := sdiff_subset.trans hb
  unfold cuts
  rw [← part_card_sum f he, ← part_card_sum f hb, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => minor_step f hk hl i

theorem cuts_loss (f : σ → κ) (hh : H ⊆ Y) (hk : K ⊆ H) :
    cuts Y f H ≤ cuts Y f K + (H \ K).card := by
  have hb : H \ K ⊆ Y := sdiff_subset.trans hh
  unfold cuts
  rw [← part_card_sum f hb, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => minor_loss _ hk

end Cerny.Pulse
