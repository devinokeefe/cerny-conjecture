module

public import Cerny.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Part 1.3. Deterministic price estimates

A nonnegative price has a minimizing word even for an infinite alphabet.
One needs only the finite set of budgets up to the length of a word of
minimum possible rank. Comparison with arbitrary competitors controls
losses on both sides.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ] (A : DFA α σ)

theorem exists_priceMinimizer {p : ℝ} (hp : 0 ≤ p) :
    ∃ w : List α, A.PriceMinimizer p w := by
  classical
  have hex : ∃ k : ℕ, ∃ w : List α, A.rank w = k := ⟨_, [], rfl⟩
  obtain ⟨v, hv⟩ := Nat.find_spec hex
  have hmin (u : List α) : A.rank v ≤ A.rank u :=
    hv.trans_le (Nat.find_min' hex ⟨u, rfl⟩)
  let f : ℕ → ℝ := fun t => (A.minRank t : ℝ) + p * t
  let T := Finset.range (v.length + 1)
  have hm (j : ℕ) (hj : j ≤ v.length) : j ∈ T := Finset.mem_range.mpr (by omega)
  obtain ⟨t, _, ht⟩ := T.exists_min_image f ⟨_, hm _ le_rfl⟩
  obtain ⟨w, hw, he⟩ := A.exists_minRank t
  refine ⟨w, ?_⟩
  intro u
  have hcomp (j : ℕ) (hj : j ≤ v.length) :
      (A.rank w : ℝ) + p * w.length ≤ (A.minRank j : ℝ) + p * j := by
    calc
      _ ≤ f t := by
        rw [he]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hw) hp)
      _ ≤ _ := ht j (hm _ hj)
  rcases le_total u.length v.length with hu | hu
  · have hr := A.minRank_le (w := u) (t := u.length) le_rfl
    exact (hcomp _ hu).trans (add_le_add (by exact_mod_cast hr) le_rfl)
  · apply (hcomp _ le_rfl).trans
    have hr := (A.minRank_le (w := v) le_rfl).trans (hmin u)
    exact add_le_add (by exact_mod_cast hr) (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hp)

namespace PriceMinimizer

variable {A} {p : ℝ} {w : List α} (h : A.PriceMinimizer p w)
include h

theorem price_le_card : p * w.length ≤ Fintype.card σ := by
  have h0 := h []
  simp only [rank_nil, List.length_nil, Nat.cast_zero, mul_zero, add_zero] at h0
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h0

theorem rank_eq_minRank (hp : 0 ≤ p) : A.rank w = A.minRank w.length := by
  apply le_antisymm _ (A.minRank_le le_rfl)
  obtain ⟨v, hv, he⟩ := A.exists_minRank w.length
  have hcost := h v
  rw [he] at hcost
  have hmul : p * (v.length : ℝ) ≤ p * w.length :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hv) hp
  have hle : (A.rank w : ℝ) ≤ A.minRank w.length := by linarith
  exact_mod_cast hle

theorem compare_minRank (hp : 0 ≤ p) (t : ℕ) :
    (A.rank w : ℝ) + p * w.length ≤ (A.minRank t : ℝ) + p * t := by
  obtain ⟨v, hv, he⟩ := A.exists_minRank t
  have hcost := h v
  rw [he] at hcost
  exact hcost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hv) hp))

theorem loss_rank (hp : 0 ≤ p) (v : List α) :
    (A.rank w : ℝ) - A.rank v ≤ p * v.length := by
  have hnonneg : 0 ≤ p * (w.length : ℝ) := mul_nonneg hp (Nat.cast_nonneg _)
  linarith [h v]

theorem loss_append (v : List α) :
    (A.rank w : ℝ) - A.rank (w ++ v) ≤ p * v.length := by
  have hv := h (w ++ v)
  rw [List.length_append, Nat.cast_add, mul_add] at hv
  linarith

theorem loss_prepend (v : List α) :
    (A.rank w : ℝ) - A.rank (v ++ w) ≤ p * v.length := by
  have hv := h (v ++ w)
  rw [List.length_append, Nat.cast_add, mul_add] at hv
  linarith

theorem loss_image (v : List α) :
    ((A.fullImage w).card : ℝ) - (A.act (A.fullImage w) v).card ≤ p * v.length := by
  simpa only [rank, fullImage_append] using h.loss_append v

theorem protected_image {L : ℕ} (hp : 0 ≤ p) (hL : p * L < 1) :
    A.Protected (A.fullImage w) L := by
  intro v hv
  apply (A.card_act_eq_iff _ _).mp
  apply le_antisymm (A.card_act_le _ _)
  by_contra! hlt
  have hnat : (A.act (A.fullImage w) v).card + 1 ≤ (A.fullImage w).card := hlt
  have hreal : ((A.act (A.fullImage w) v).card : ℝ) + 1 ≤ (A.fullImage w).card := by
    exact_mod_cast hnat
  have hprice : p * (v.length : ℝ) ≤ p * L :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hv) hp
  linarith [h.loss_image v]

theorem fullImage_prepend_eq {v : List α} (hv : p * v.length < 1) :
    A.fullImage (v ++ w) = A.fullImage w := by
  apply Finset.eq_of_subset_of_card_le (A.fullImage_append_subset v w)
  change A.rank w ≤ A.rank (v ++ w)
  by_contra! hlt
  have hnat : A.rank (v ++ w) + 1 ≤ A.rank w := hlt
  have hreal : (A.rank (v ++ w) : ℝ) + 1 ≤ A.rank w := by exact_mod_cast hnat
  linarith [h.loss_prepend v]

theorem meets_fibre {v : List α} (hv : p * v.length < 1)
    {y : σ} (hy : y ∈ A.fullImage w) :
    ∃ x ∈ A.fullImage v, A.evalFrom x w = y := by
  rw [← h.fullImage_prepend_eq hv, fullImage_append] at hy
  exact A.mem_act.mp hy

end PriceMinimizer

end DFA
