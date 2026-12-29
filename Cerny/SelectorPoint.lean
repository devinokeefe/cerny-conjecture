module

public import Cerny.SelectorIteration

/-!
# Case B, Part 3.1. The protected-point argument

A first-hit count on all states contradicts the comparison against a
protected input. A second comparison produces a small nonempty fibre,
with a single pair of separating menus for all input rows and maps.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ]
  {A : DFA α σ} {R : Finset σ} {p : σ} {b : List α}
  {T L B m : ℕ} {c β : ℝ}

theorem ForcedHit.private_of_comparison (h : A.ForcedHit b p T)
    (hc : A.StronglyConnected) (hne : R.Nonempty) (hr : A.Protected R T)
    (hcomp : A.WordComparison L c) (hpos : 0 ≤ c)
    (hbudget : L + m * (b.length + B + Fintype.card σ) + b.length ≤ T)
    (hlarge : (Fintype.card σ : ℝ) < c * R.card * m) :
    A.Private (A.fullImage b) p B := by
  refine ⟨h.mem (by omega), ?_⟩
  intro w hw y hy he
  by_contra hn
  obtain ⟨q, rfl⟩ := A.mem_fullImage.mp hy
  obtain ⟨v, hv, hvlen⟩ := hc.short_route (A.evalFrom p w) q
  let u := b ++ w ++ v
  have hloop : A.evalFrom q u = q := by
    simp only [u, evalFrom_of_append, he, hv]
  have hstep (x : σ) (hx : A.evalFrom x b = p) : A.evalFrom x u = q := by
    simp only [u, evalFrom_of_append, hx, hv]
  have hlen : u.length ≤ b.length + B + Fintype.card σ := by
    simp only [u, List.length_append]
    omega
  have hmul := Nat.mul_le_mul_left m hlen
  obtain ⟨t, ht, ht'⟩ := hcomp.sparse_fibre hne hr (repeatWord u m) q
    (by rw [repeatWord_length]; omega)
  have hm := h.many_antecedents (v := t) (m := m) hloop hn hstep (by omega)
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hm) (mul_nonneg hpos (Nat.cast_nonneg _))).trans ht') hlarge

theorem ForcedHit.small_extension (h : A.ForcedHit b p T)
    (hne : R.Nonempty) (hr : A.Protected R T) (hpriv : A.Private (A.fullImage b) p B)
    (hcomp : A.WordComparison L c) (hpos : 0 ≤ c)
    (hbudget : L + b.length ≤ T)
    (hlarge : 1 < c * R.card * β) :
    ∃ a : List α, a.length ≤ L ∧ A.Private (A.fullImage (a ++ b)) p B ∧
      ((A.wordFibre (a ++ b) p).card : ℝ) < β * Fintype.card σ := by
  obtain ⟨a, ha, hm⟩ := hcomp.sparse_fibre hne hr b p hbudget
  refine ⟨a, ha, hpriv.restrict (A.fullImage_append_subset _ _) (h a (by omega)), ?_⟩
  have hn : 0 < (Fintype.card σ : ℝ) := Nat.cast_pos.mpr A.card_pos
  by_contra! hle
  have hlt := mul_lt_mul_of_pos_right hlarge hn
  rw [one_mul, mul_assoc (c * R.card)] at hlt
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_left hle
    (mul_nonneg hpos (Nat.cast_nonneg _))).trans hm) hlt

end DFA
