module

public import Cerny.MarkerMetric

/-! # G. Simultaneous occurrence of all pairs in a large subset -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Finset Filter

universe u v

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y U : Finset (Fin n)} {L : Draw ι}

theorem repeated (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (L : Draw ι) (k : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : FiniteLaw Ω) (T : Ω → Finset (Fin n)),
      ∀ x y, p.prob (fun i => x ∈ T i ∧ y ∈ T i) = freq A Y L x y ^ k := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, FiniteLaw.point (), fun _ => univ, ?_⟩
    intro x y
    simp [FiniteLaw.prob]
  | succ k ih =>
    obtain ⟨Ω, inst, p, T, h⟩ := ih
    let _ : Fintype Ω := inst
    refine ⟨L.Ω × Ω, inferInstance, L.law.prod p, fun ij => A.act Y (L.word ij.1) ∩ T ij.2, ?_⟩
    intro x y
    rw [FiniteLaw.prob, FiniteLaw.mean_prod, pow_succ', ← h x y]
    unfold freq FiniteLaw.prob
    rw [← FiniteLaw.mean_mul]
    congr 1
    funext i
    by_cases hx : x ∈ A.act Y (L.word i) <;> by_cases hy : y ∈ A.act Y (L.word i) <;>
      simp [hx, hy]

variable {Ω : Type} [Fintype Ω] {δ ε : ℝ} {k : ℕ}

theorem card_mean (p : FiniteLaw Ω) (U : Finset (Fin n)) (T : Ω → Finset (Fin n)) :
    p.mean (fun i => ((U ∩ T i).card : ℝ)) =
      ∑ x ∈ U, p.prob (fun i => x ∈ T i ∧ x ∈ T i) := by
  classical
  unfold FiniteLaw.prob
  rw [← FiniteLaw.mean_sum]
  congr 1
  funext i
  simp [flag]

theorem joint (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hf : ∀ x ∈ U, δ ≤ freq A Y L x x) (k : ℕ)
    (hL : 0 < U.card * δ^k - n * ((n:ℝ)^2 * ε^k)) :
    ∃ V ⊆ U, U.card * δ^k - n * ((n:ℝ)^2 * ε^k) ≤ (V.card:ℝ) ∧
      ∀ x ∈ V, ∀ y ∈ V, ε < freq A Y L x y := by
  classical
  obtain ⟨Ω, inst, p, T, h⟩ := repeated A Y L k
  let _ : Fintype Ω := inst
  let B := univ.filter fun z : Fin n × Fin n => freq A Y L z.1 z.2 ≤ ε
  let bad := fun i => ∃ z ∈ B, z.1 ∈ T i ∧ z.2 ∈ T i
  have hbad : p.prob bad ≤ (n:ℝ)^2 * ε^k := by
    apply le_trans (p.prob_exists_le_sum B (fun z i => z.1 ∈ T i ∧ z.2 ∈ T i))
    apply le_trans (b := ∑ _ ∈ B, ε^k)
    · apply sum_le_sum
      intro z hz
      rw [h]
      exact pow_le_pow_left₀ (L.law.prob_nonneg _) (mem_filter.mp hz).2 _
    · rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hε _)
      have hc := card_le_univ B
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hc
  have hgood : U.card * δ^k ≤ p.mean (fun i => ((U ∩ T i).card : ℝ)) := by
    rw [card_mean, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (pow_le_pow_left₀ hδ (hf x hx) k).trans_eq (h x x).symm
  obtain ⟨i, hi⟩ := p.exists_le_mean
    (fun i => (n:ℝ) * flag (bad i) - ((U ∩ T i).card:ℝ))
  rw [FiniteLaw.mean_sub, FiniteLaw.mul_mean] at hi
  have hb := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg (α := ℝ) n)
  unfold FiniteLaw.prob at hb
  have hi' : U.card * δ^k - n * ((n:ℝ)^2 * ε^k) ≤
      ((U ∩ T i).card:ℝ) - (n:ℝ) * flag (bad i) := by
    linarith only [hi, hb, hgood]
  have hn : ¬ bad i := by
    intro hf'
    rw [flag_of_true hf', mul_one] at hi'
    have hc : ((U ∩ T i).card:ℝ) ≤ n := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_univ (U ∩ T i))
    exact (hL.trans_le hi').not_ge (sub_nonpos.mpr hc)
  rw [flag_of_false hn, mul_zero, sub_zero] at hi'
  refine ⟨_, inter_subset_left, hi', ?_⟩
  intro x hx y hy
  exact lt_of_not_ge fun hxy => hn ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hxy⟩,
    (mem_inter.mp hx).2, (mem_inter.mp hy).2⟩

end Cerny.Marker
