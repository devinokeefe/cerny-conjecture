module

public import Cerny.FanCell

/-!
# Case B, Part 5.1. Exact fractional incidence

Independently of any optimality hypothesis, the inclusion probability
at one label can be reduced to any smaller positive value, preserving
all the other inclusion probabilities.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {σ α Ω : Type*} {A : DFA α σ} {H : ℕ} [Fintype Ω]

def splitLaw (d e : FiniteLaw Ω) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    FiniteLaw Ω where
  wt i := p * d.wt i + (1 - p) * e.wt i
  nonneg i := add_nonneg (mul_nonneg hp (d.nonneg i))
    (mul_nonneg (sub_nonneg.mpr hp') (e.nonneg i))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      d.sum_eq_one, e.sum_eq_one]
    ring

theorem splitLaw_mean (d e : FiniteLaw Ω) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Ω → ℝ) :
    (splitLaw d e p hp hp').mean f = p * d.mean f + (1 - p) * e.mean f := by
  simp [FiniteLaw.mean, splitLaw, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]

variable [Fintype σ] [DecidableEq σ]

/-- Coordinate incidence under a cover law. -/
def incidence (q : FiniteLaw (Boxes A H)) (x : σ) : ℝ :=
  q.prob fun C => x ∈ C.body

/-- B5.1.3. Split the law between retaining the original draw and
deleting precisely one specified label. -/
theorem thin_one (q : FiniteLaw (Boxes A H)) (x : σ)
    {t : ℝ} (ht : 0 < t) (hx : t ≤ incidence q x) :
    ∃ q' : FiniteLaw (Boxes A H), incidence q' x = t ∧
      ∀ y, y ≠ x → incidence q' y = incidence q y := by
  let f : Boxes A H → Boxes A H :=
    fun C => ⟨C.body.erase x, C.cell.sub (Finset.erase_subset _ _)⟩
  have hpos := ht.trans_le hx
  let p := t / incidence q x
  have hp : 0 ≤ p := div_nonneg ht.le hpos.le
  have hp' : p ≤ 1 := (div_le_one hpos).mpr hx
  have ho (y : σ) : incidence (splitLaw q (q.transport f) p hp hp') y =
      p * incidence q y + (1 - p) *
        q.mean (fun C => flag (y ∈ C.body.erase x)) := by
    unfold incidence FiniteLaw.prob
    rw [splitLaw_mean, FiniteLaw.mean_transport]
    rfl
  refine ⟨splitLaw q (q.transport f) p hp hp', ?_, ?_⟩
  · rw [ho]
    simp [p, hpos.ne']
  · intro y hy
    rw [ho]
    have hh (C : Boxes A H) : y ∈ C.body.erase x ↔ y ∈ C.body :=
      Finset.mem_erase.trans (and_iff_right hy)
    simp only [hh]
    unfold incidence FiniteLaw.prob
    ring

/-- B5.1.4. Exact cover on a prescribed state set. -/
theorem thin_all (q : FiniteLaw (Boxes A H)) (X : Finset σ)
    {t : ℝ} (ht : 0 < t) (hx : ∀ x ∈ X, t ≤ incidence q x) :
    ∃ q' : FiniteLaw (Boxes A H), (∀ x ∈ X, incidence q' x = t) ∧
      ∀ y ∉ X, incidence q' y = incidence q y := by
  induction X using Finset.induction_on with
  | empty => exact ⟨q, by simp, by simp⟩
  | @insert x S hxS ih =>
    obtain ⟨q₀, h₀, h₁⟩ := ih (fun y hy => hx y (Finset.mem_insert_of_mem hy))
    obtain ⟨q', he, h'⟩ := thin_one q₀ x ht
      ((hx x (Finset.mem_insert_self _ _)).trans_eq (h₁ x hxS).symm)
    refine ⟨q', ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hmem
      · exact he
      · exact (h' y (by rintro rfl; contradiction)).trans (h₀ y hmem)
    · intro y hy
      rw [Finset.mem_insert, not_or] at hy
      exact (h' y hy.1).trans (h₁ y hy.2)

end Cerny.Fan
