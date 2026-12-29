module

public import Cerny.RowanInput
public import Cerny.CodeSparse

/-!
# Rowan (4). Marks under a deterministic map

The relative threshold is essential. If every positive member of a
fibre is relatively close to an integer, the sum is relatively close
to the sum of those integers. Equality at the threshold is retained.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Finset

variable {n : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {p : Fin n → ℝ} {B v : ℝ}

open scoped Classical in
def marks (A : DFA ι (Fin n)) (p : Fin n → ℝ) (B v : ℝ) (w : List ι) :=
  univ.filter (Mark B v (A.pushRow w p))

@[simp] theorem mem_marks {w : List ι} {x : Fin n} :
    x ∈ marks A p B v w ↔ Mark B v (A.pushRow w p) x := by
  classical
  simp only [marks, mem_filter, mem_univ, true_and]

theorem marks_mono {u : ℝ} (hu : u ≤ v) (w : List ι) :
    marks A p B v w ⊆ marks A p B u w := by
  intro x hx
  obtain ⟨hx, hb, hv⟩ := mem_marks.mp hx
  exact mem_marks.mpr ⟨hx, hb, fun k =>
    (mul_le_mul_of_nonneg_right hu hx.le).trans (hv k)⟩

theorem marked_sum (S : Finset (Fin n)) (hp : ∀ x, 0 ≤ p x)
    (h : 0 < ∑ x ∈ S, p x) (hb : (∑ x ∈ S, p x) ≤ B)
    (ht : ∀ k : ℕ, v * (∑ x ∈ S, p x) ≤ |(∑ x ∈ S, p x) - k|) :
    ∃ x ∈ S, Mark B v p x := by
  classical
  by_contra hn
  have hv (x : Fin n) (hx : x ∈ S) :
      ∃ k : ℕ, |p x - k| ≤ v * p x ∧ (0 < p x → |p x - k| < v * p x) := by
    rcases (hp x).eq_or_lt with h0 | h0
    · exact ⟨0, by simp [← h0], by simp [← h0]⟩
    have hx' : p x ≤ B := (single_le_sum (fun y _ => hp y) hx).trans hb
    have he : ¬ ∀ k : ℕ, v * p x ≤ |p x - k| :=
      fun hq => hn ⟨x, hx, h0, hx', hq⟩
    obtain ⟨k, hk⟩ := not_forall.mp he
    exact ⟨k, (lt_of_not_ge hk).le, fun _ => lt_of_not_ge hk⟩
  choose! k hk using hv
  have hh : ∃ x ∈ S, 0 < p x := by
    by_contra! hx
    exact h.not_ge (sum_nonpos hx)
  obtain ⟨x, hx, hx'⟩ := hh
  have hl := sum_lt_sum (s := S) (fun i hi => (hk i hi).1)
    ⟨x, hx, (hk x hx).2 hx'⟩
  apply (ht (∑ i ∈ S, k i)).not_gt
  rw [Nat.cast_sum, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans_lt hl

theorem marks_append (A : DFA ι (Fin n)) (hp : ∀ x, 0 ≤ p x) (B v : ℝ)
    (w g : List ι) :
    marks A p B v (w ++ g) ⊆ A.act (marks A p B v w) g := by
  intro y hy
  rw [mem_marks, A.pushRow_append] at hy
  have he : A.pushRow g (A.pushRow w p) y = ∑ x ∈ fibre A g y, A.pushRow w p x := by
    rw [A.pushRow_apply, fibre, sum_filter]
  obtain ⟨h, hb, ht⟩ := hy
  rw [he] at h hb ht
  have hpos (x : Fin n) : 0 ≤ A.pushRow w p x := by
    rw [A.pushRow_apply]
    apply sum_nonneg
    intro i _
    split
    · exact hp _
    · exact le_rfl
  obtain ⟨x, hx, hx'⟩ := marked_sum _ hpos h hb ht
  exact A.mem_act.mpr ⟨x, mem_marks.mpr hx', mem_fibre.mp hx⟩

end Cerny.Rowan
