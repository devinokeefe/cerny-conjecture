module

public import Cerny.RecordsStopSeeds

/-!
# Common selector. A pair hit by the random seed set
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan.Seeds

variable {n : ℕ} {τ : ℝ} {H : Finset (Finset (Fin n))}

def hits (H : Finset (Finset (Fin n))) (f : Fin n → Bool) :=
  ∑ S ∈ H, flag (S ⊆ marked f)

theorem first_moment (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (h : ∀ S ∈ H, S.card = 2) :
    (law n hτ hu).mean (hits H) = H.card * τ^2 := by
  unfold hits
  rw [FiniteLaw.mean_sum _ H (fun S f => flag (S ⊆ marked f))]
  apply (Finset.sum_congr rfl (g := fun _ => τ^2) ?_).trans
  · rw [Finset.sum_const, nsmul_eq_mul]
  intro S hs
  simpa only [FiniteLaw.prob, h S hs] using probability hτ hu S

theorem crossed (hτ : 0 ≤ τ) (hu : τ ≤ 1) (h : ∀ S ∈ H, S.card = 2)
    (hd : ∀ S ∈ H, ∀ T ∈ H, S ≠ T → Disjoint S T)
    {S T : Finset (Fin n)} (hs : S ∈ H) (ht : T ∈ H) :
    (law n hτ hu).mean (fun f => flag (S ⊆ marked f) * flag (T ⊆ marked f)) ≤
      τ^4 + (if T = S then τ^2 else 0) := by
  have he (f : Fin n → Bool) : flag (S ⊆ marked f) * flag (T ⊆ marked f) =
      flag (S ∪ T ⊆ marked f) := by
    rw [Finset.union_subset_iff]
    by_cases h₁ : S ⊆ marked f <;> by_cases h₂ : T ⊆ marked f <;> simp [h₁,h₂]
  simp_rw [he]
  change (law n hτ hu).prob (fun f => S ∪ T ⊆ marked f) ≤ _
  rw [probability]
  by_cases hst : T = S
  · rw [hst, Finset.union_idempotent, h S hs, ite_eq_left rfl]
    exact le_add_of_nonneg_left (by positivity)
  · rw [ite_eq_right hst, add_zero, Finset.card_union_of_disjoint (hd S hs T ht (Ne.symm hst)),
      h S hs, h T ht]

theorem second_moment (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (h : ∀ S ∈ H, S.card = 2) (hd : ∀ S ∈ H, ∀ T ∈ H, S ≠ T → Disjoint S T) :
    let q := H.card * τ^2
    (law n hτ hu).mean (fun f => hits H f ^ 2) ≤ q + q^2 := by
  intro q
  let p := law n hτ hu
  have he (S : Finset (Fin n)) (hs : S ∈ H) :
      p.mean (fun f => flag (S ⊆ marked f) * hits H f) ≤ H.card * τ^4 + τ^2 := by
    simp only [hits, Finset.mul_sum]
    rw [p.mean_sum H (fun T f => flag (S ⊆ marked f) * flag (T ⊆ marked f))]
    apply (Finset.sum_le_sum (fun _ ht => crossed hτ hu h hd hs ht)).trans_eq
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_eq' _ S, ite_eq_left hs]
  have hs (f : Fin n → Bool) : hits H f ^ 2 =
      ∑ S ∈ H, flag (S ⊆ marked f) * hits H f := by
    rw [← Finset.sum_mul, sq]
    rfl
  simp_rw [hs]
  rw [FiniteLaw.mean_sum _ H (fun S f => flag (S ⊆ marked f) * hits H f)]
  apply (Finset.sum_le_sum he).trans_eq
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold q
  ring

theorem hit_probability (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (h : ∀ S ∈ H, S.card = 2) (hd : ∀ S ∈ H, ∀ T ∈ H, S ≠ T → Disjoint S T)
    (hq : 1 ≤ (H.card : ℝ) * τ^2) :
    (1:ℝ) / 2 ≤ (law n hτ hu).prob (fun f => ∃ S ∈ H, S ⊆ marked f) := by
  let q := H.card * τ^2
  have hstep (f : Fin n → Bool) : (4 * q) * hits H f ≤ hits H f ^ 2 +
      (4 * q^2) * flag (∃ S ∈ H, S ⊆ marked f) := by
    by_cases hf : ∃ S ∈ H, S ⊆ marked f
    · rw [flag_of_true hf]
      linarith only [sq_nonneg (hits H f - 2*q)]
    · have he : hits H f = 0 := Finset.sum_eq_zero fun S hs =>
        flag_of_false (fun ht => hf ⟨S, hs, ht⟩)
      rw [flag_of_false hf, he]
      norm_num
  have ht := (law n hτ hu).mean_mono hstep
  rw [FiniteLaw.mul_mean, first_moment hτ hu h, FiniteLaw.mean_add, FiniteLaw.mul_mean] at ht
  have hq' : q ≤ q^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans hq) hq
  have hpos : 0 < q := zero_lt_one.trans_le hq
  apply le_of_mul_le_mul_left _ (show 0 < 4 * q^2 by positivity)
  unfold FiniteLaw.prob
  unfold q at *
  linarith only [ht, second_moment hτ hu h hd, hq']

end Cerny.Rowan.Seeds
