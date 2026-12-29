module

public import Cerny.FanSafety

/-!
# Case B, Part 5.7. From safe labels to the contradiction

Integrating the safe mass directly charges each cell either to its
cardinality or to a certified miss at one good root. At every root,
the event is the union over all possible presentations. Its bound
comes from the adaptive tree, with no choice depending on the final
random cell.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {a b x : σ} {H t m u k L H₀ : ℕ} {S : Finset σ}
    {μ : σ → ℝ} {G Y : σ → Prop} {δ : ℝ}

omit [DecidableEq σ] in
theorem weight_complement (μ : σ → ℝ) (Y : σ → Prop) :
    weight μ Y + weight μ (fun x => ¬Y x) = ∑ x, μ x := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : Y x <;> simp [h]

/-- The cover-weighted sum of all cell sizes. -/
theorem mean_card (p : Packing A L Finset.univ) :
    p.value * p.boxes.mean (fun C => (C.body.card : ℝ)) = Fintype.card σ := by
  simpa using p.integrate (m := fun _ => 1) (Finset.subset_univ _)

def Certified (A : DFA α σ) (a b : σ) (t H m k : ℕ) (G : σ → Prop)
    (x : σ) (C : Boxes A L) : Prop :=
  G x ∧ C.body.card ≤ k ∧ Miss A a b t H m x C.body

omit [DecidableEq σ] in
/-- B5.7.6. Pointwise charge to either size or certification. -/
theorem cover_point (C : Boxes A L) (hm : Feasible A L μ)
    (h : C.body.card ≤ k → ∀ y ∈ C.body, Y y →
      ∃ x, G x ∧ Miss A a b t H m x C.body) :
    (k : ℝ) * (∑ y ∈ C.body, μ y * flag (Y y)) ≤ (C.body.card : ℝ) +
      k * ∑ x, flag (Certified A a b t H m k G x C) := by
  have hμ : (∑ y ∈ C.body, μ y * flag (Y y)) ≤ 1 :=
    (Finset.sum_le_sum fun y _ =>
      mul_le_of_le_one_right (hm.nonneg y) (flag_le_one _)).trans (hm.bound _ C.cell)
  have hk := mul_le_of_le_one_right (Nat.cast_nonneg k) hμ
  have h₀ : 0 ≤ ∑ x, flag (Certified A a b t H m k G x C) :=
    Finset.sum_nonneg fun _ _ => flag_nonneg _
  by_cases hc : C.body.card ≤ k
  · by_cases he : ∃ y ∈ C.body, Y y
    · obtain ⟨y, hy, hy'⟩ := he
      obtain ⟨x, hx, hx'⟩ := h hc y hy hy'
      have h₁ := Finset.single_le_sum
        (f := fun z => flag (Certified A a b t H m k G z C))
        (fun _ _ => flag_nonneg _) (Finset.mem_univ x)
      have ht : Certified A a b t H m k G x C := ⟨hx, hc, hx'⟩
      rw [flag_of_true ht] at h₁
      exact hk.trans ((le_mul_of_one_le_right (Nat.cast_nonneg k) h₁).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    · have hz : (∑ y ∈ C.body, μ y * flag (Y y)) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [flag_of_false (show ¬Y y from fun ht => he ⟨y, hy, ht⟩), mul_zero]
      rw [hz, mul_zero]
      positivity
  · exact (hk.trans (Nat.cast_le.mpr (le_of_not_ge hc))).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) h₀))

theorem certified_cover (p : Packing A L Finset.univ) (hl : L ≤ H) (hd : 0 ≤ δ)
    (x : σ) (k : ℕ) :
    p.value * p.boxes.prob
      (Certified A a b t H m k (Good p a b t m δ) x) ≤ (branches m (k + 1) : ℝ) * δ := by
  by_cases hg : Good p a b t m δ x
  · refine (mul_le_mul_of_nonneg_left (p.boxes.prob_mono ?_) p.nonneg).trans
      (miss_bound (a := a) (b := b) (t := t) (x := x) (H := H) (p := p.boxes)
        p.nonneg hd (fun S hs => (hs.cover_miss p hl).trans_le hg) k)
    exact fun _ h => h.2
  · have he (C : Boxes A L) : ¬Certified A a b t H m k (Good p a b t m δ) x C :=
      fun h => hg h.1
    simp only [FiniteLaw.prob, flag_of_false (he _), FiniteLaw.mean_const, mul_zero]
    positivity

/-- B5.7.7. A global bound on the total mass of safe roots. -/
theorem cover_sum (p : Packing A L Finset.univ) (hl : L ≤ H)
    (hd : 0 ≤ δ) (hm : Feasible A L μ)
    (h : ∀ C : Boxes A L, C.body.card ≤ k → ∀ y ∈ C.body, Y y →
      ∃ x, Good p a b t m δ x ∧ Miss A a b t H m x C.body) :
    (k : ℝ) * weight μ Y ≤ Fintype.card σ +
      k * (Fintype.card σ * ((branches m (k + 1) : ℝ) * δ)) := by
  let f (x : σ) (C : Boxes A L) :=
    flag (Certified A a b t H m k (Good p a b t m δ) x C)
  have hz := mul_le_mul_of_nonneg_left
    (p.boxes.mean_mono fun C => cover_point C hm (h C)) p.nonneg
  rw [FiniteLaw.mul_mean, FiniteLaw.mean_add, FiniteLaw.mul_mean, mul_left_comm,
    p.integrate (Finset.subset_univ _), mul_add, mean_card, mul_left_comm p.value,
    p.boxes.mean_sum Finset.univ f, Finset.mul_sum Finset.univ (fun j => p.boxes.mean (f j)) p.value] at hz
  refine hz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)))
  have hu (x : σ) : p.value * p.boxes.mean (f x) ≤ (branches m (k + 1) : ℝ) * δ :=
    certified_cover p hl hd x k
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun x _ => hu x)

end Cerny.Fan
