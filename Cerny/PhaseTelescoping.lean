module

public import Cerny.PhaseFeatures

/-!
# B.2. Dyadic energy telescoping

The dyadic scales are the regularization parameter t. The auxiliary
parameter δ i depends only on the unshifted base loss for column i.
The conclusion holds for every choice of a different translation
at each column.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Rows

open Finset

variable {Ω R Q G I : Type*} [Fintype Ω] [Fintype R] [Fintype Q] [Fintype I]

/-- One scale of approximate optimality data, after selection of δ. -/
structure Scale (N : G → Rows Ω R Q) (p δ : I → ℝ) (b : I → Q → ℝ) (Λ : ℝ) where
  t : ℝ
  a : I → Q → ℝ
  u : I → ℝ
  gap : G → I → ℝ
  t_nonneg : 0 ≤ t
  u_nonneg : ∀ i, 0 ≤ u i
  u_le : ∀ i, u i ≤ 1 / 2
  bound : ∀ g i, (N g).Gap t (δ i) (b i) (a i) (u i) (gap g i)
  total : ∀ g, ∑ i, p i * gap g i ≤ Λ

namespace Scale

variable {N : G → Rows Ω R Q} {p δ : I → ℝ} {b : I → Q → ℝ} {Λ : ℝ}
    (s : Scale N p δ b Λ)

def atVector (g : I → G) (z : I → Q → ℝ) : ℝ :=
  ∑ i, p i * (N (g i)).energy s.t (b i) (z i) (s.u i)

def totalEnergy (g : I → G) : ℝ := s.atVector g s.a

omit [Fintype Q] in
lemma u_le_one (i : I) : s.u i ≤ 1 := by linarith [s.u_le i]

lemma replace (hp : ∀ i, 0 ≤ p i) (hΛ : 0 ≤ Λ) (g : I → G) (z : I → Q → ℝ) :
    s.totalEnergy g ≤ s.atVector g z + 4 * Fintype.card Q * Λ := by
  obtain ⟨e, _, he, hr⟩ := energy_replacement N s.t_nonneg hp s.u_nonneg s.u_le_one
    s.bound hΛ s.total
  have h := (sum_le_sum (s := univ) fun i _ => hr (g i) i (z i)).trans he
  simp_rw [mul_sub, sum_sub_distrib] at h
  exact (sub_le_iff_le_add'.mp h)

lemma init (hp : ∀ i, 0 ≤ p i) (hb : ∀ i q, |b i q| ≤ 1) (hΛ : 0 ≤ Λ) (g : I → G) :
    s.totalEnergy g ≤ (∑ i, p i) * (s.t * Fintype.card R) + 4 * Fintype.card Q * Λ := by
  apply (s.replace hp hΛ g b).trans
  refine add_le_add ?_ le_rfl
  unfold atVector
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (((N (g i)).energy_init (s.u_nonneg i) (s.u_le_one i) s.t_nonneg).trans
      (mul_le_mul_of_nonneg_left ((N (g i)).D_le_card (hb i)) s.t_nonneg)) (hp i)

omit [Fintype Q] in
lemma last (hp : ∀ i, 0 ≤ p i) (g : I → G) (ht : 2 * (Fintype.card R : ℝ) ≤ s.t) :
    ∑ i, p i * (N (g i)).C (b i) (b i) ≤ 2 * s.totalEnergy g := by
  unfold totalEnergy atVector
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left ((N (g i)).energy_last ht) (hp i)

variable [Fintype G] [Nonempty G]

/-- B.2.23. Comparison at adjacent scales. A change of slope is allowed. -/
theorem step (s' : Scale N p δ b Λ) (ht : s'.t = 2 * s.t)
    (hp : ∀ i, 0 ≤ p i) (hδ : ∀ i, 0 < δ i) (hΛ : 0 ≤ Λ) (g : I → G) :
    s'.totalEnergy g ≤ s.totalEnergy g +
      (4 * (∑ i, p i * δ i) + 196 * (Fintype.card Q + 1 : ℝ) * Λ) := by
  have hs := scalar_shift_bound N s.t_nonneg hp hδ s.u_nonneg s.u_le s.bound hΛ s.total g
  have h : s'.atVector g s.a ≤ s.totalEnergy g +
      2 * ∑ i, p i * (s.t * (N (g i)).D (s.a i) (s.a i)) := by
    unfold totalEnergy atVector
    rw [ht, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm 2, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((N (g i)).energy_step (s'.u_nonneg i) (s'.u_le_one i) s.t_nonneg) (hp i)
  linarith [s'.replace hp hΛ g s.a, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Q)) hΛ]

end Scale

variable [Fintype G] [Nonempty G]

/-- B.2.24. Quantitative simultaneous translated-square estimate.
The cost from all chosen translations is bounded by the per-translation
gap multiplied by O(n) and the number of scales. -/
theorem translated_squares {N : G → Rows Ω R Q} {p δ : I → ℝ} {b : I → Q → ℝ}
    {Λ : ℝ} (s : ℕ → Scale N p δ b Λ)
    (m : ℕ) (hstep : ∀ i < m, (s (i+1)).t = 2 * (s i).t)
    (hmax : 2 * (Fintype.card R : ℝ) ≤ (s m).t)
    (hp : ∀ i, 0 ≤ p i) (hb : ∀ i q, |b i q| ≤ 1)
    (hδ : ∀ i, 0 < δ i) (hΛ : 0 ≤ Λ) (g : I → G) :
    ∑ i, p i * (N (g i)).C (b i) (b i) ≤
      2 * ((∑ i, p i) * ((s 0).t * Fintype.card R) + 4 * Fintype.card Q * Λ +
        m * (4 * (∑ i, p i * δ i) + 196 * (Fintype.card Q + 1 : ℝ) * Λ)) := by
  let c := 4 * (∑ i, p i * δ i) + 196 * (Fintype.card Q + 1 : ℝ) * Λ
  have htel (t : ℕ) (ht : t ≤ m) :
      (s t).totalEnergy g ≤ (s 0).totalEnergy g + t * c := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := (s t).step (s (t+1)) (hstep t ht) hp hδ hΛ g
      apply h.trans
      rw [Nat.cast_succ, add_mul, one_mul]
      change (s t).totalEnergy g + c ≤ _
      rw [← add_assoc ((s 0).totalEnergy g) ((t : ℝ) * c) c]
      exact add_le_add (ih (Nat.le_of_succ_le ht)) le_rfl
  apply ((s m).last hp g hmax).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (htel m le_rfl).trans (add_le_add ((s 0).init hp hb hΛ g) le_rfl)

end Cerny.Phase.Rows
