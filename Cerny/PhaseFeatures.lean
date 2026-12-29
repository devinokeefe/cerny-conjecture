module

public import Cerny.PhaseEnergy

/-!
# B.2. Features for translated row moments

There are n+1 scalar features, including an intercept, and 2n vector
features. Both dimensions are independent of the translation menu,
the number of cells and the number of minimizing actions.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Rows

open Finset

variable {Ω R Q G I : Type*} [Fintype Ω] [Fintype R] [Fintype Q]

def scalarFeature (t δ u : ℝ) (a : Q → ℝ) : Q ⊕ Unit → ℝ :=
  Sum.elim (fun q => a q ^ 2 * ((1 - u) * t)) (fun _ => -(δ * u))

def vectorFeature (t u : ℝ) (b a : Q → ℝ) : Q ⊕ Q → ℝ :=
  Sum.elim (b - a) (fun q => a q * (-(slope u * t)))

variable (M : Rows Ω R Q)

def scalarRow : Q ⊕ Unit → ℝ :=
  Sum.elim (M.coefficient (fun _ _ => 1)) (fun _ => 1)

def vectorRow (x : Q → ℝ) : Q ⊕ Q → ℝ :=
  Sum.elim (M.coefficient (fun ω _ => M.row x ω))
    (M.coefficient (fun ω r => x (M.X ω r)))

lemma scalar_pairing (t δ u : ℝ) (a : Q → ℝ) :
    ∑ j, M.scalarRow j * scalarFeature t δ u a j =
      tangentError δ u (t * M.D a a) := by
  have h : ∑ q, M.coefficient (fun _ _ => 1) q * a q ^ 2 = M.D a a := by
    rw [coefficient_eval _ _ (fun q => a q ^ 2), D_self]
    simp
  rw [Fintype.sum_sum_type]
  simp only [scalarRow, scalarFeature, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, one_mul]
  simp_rw [← mul_assoc, ← sum_mul, h]
  unfold tangentError
  ring

lemma vector_pairing (t u : ℝ) (b a x : Q → ℝ) :
    ∑ j, M.vectorRow x j * vectorFeature t u b a j = M.direction t b a u x := by
  rw [Fintype.sum_sum_type]
  simp only [vectorRow, vectorFeature, Sum.elim_inl, Sum.elim_inr]
  simp_rw [← mul_assoc, ← sum_mul]
  rw [C_coefficient, D_coefficient]
  unfold direction
  ring

variable [Fintype I] (N : G → Rows Ω R Q)
variable {t Λ : ℝ} {p δ u : I → ℝ} {a b : I → Q → ℝ} {Δ : G → I → ℝ}

/-- B.2.21. A different fixed translation may be chosen for every index. -/
theorem scalar_shift_bound [Fintype G] [Nonempty G]
    (ht : 0 ≤ t) (hp : ∀ i, 0 ≤ p i) (hδ : ∀ i, 0 < δ i)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1 / 2)
    (hgap : ∀ g i, (N g).Gap t (δ i) (b i) (a i) (u i) (Δ g i))
    (hΛ : 0 ≤ Λ) (hsum : ∀ g, ∑ i, p i * Δ g i ≤ Λ) (g₀ : I → G) :
    ∑ i, p i * (t * (N (g₀ i)).D (a i) (a i)) ≤
      2 * (∑ i, p i * δ i) + (Fintype.card Q + 1 : ℝ) * (96 * Λ) := by
  let y (g : G) (i : I) := t * (N g).D (a i) (a i)
  have hmax (i : I) : ∃ g, ∀ g', y g' i ≤ y g i := by
    obtain ⟨g, _, hg⟩ := exists_max_image univ (fun g => y g i) univ_nonempty
    exact ⟨g, fun g' => hg g' (mem_univ _)⟩
  choose pick hpick using hmax
  have hs := scalar_uniform (fun j i => scalarFeature t (δ i) (u i) (a i) j)
    (fun g => (N g).scalarRow) p δ u y Δ pick Λ hp hδ hu'
    (fun g i => mul_nonneg ht ((N g).D_nonneg _)) (fun g i => hpick i g)
    (fun g i => (N g).scalar_pairing _ _ _ _)
    (fun g i => (hgap g i).nonneg (hu i) (by linarith [hu' i]))
    (fun g i => (hgap g i).scalar ht (hδ i)) hΛ hsum
  simp only [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one] at hs
  exact (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (hpick i (g₀ i)) (hp i)).trans hs

/-- B.2.22. Simultaneous energy comparison to *every* replacement vector.
The bound on total error has feature dimension 2n. -/
theorem energy_replacement (ht : 0 ≤ t) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (hgap : ∀ g i, (N g).Gap t (δ i) (b i) (a i) (u i) (Δ g i))
    (hΛ : 0 ≤ Λ) (hsum : ∀ g, ∑ i, p i * Δ g i ≤ Λ) :
    ∃ e : I → ℝ, (∀ i, 0 ≤ e i) ∧ ∑ i, e i ≤ 4 * Fintype.card Q * Λ ∧
      ∀ g i a', p i * ((N g).energy t (b i) (a i) (u i) -
                           (N g).energy t (b i) a' (u i)) ≤ e i := by
  obtain ⟨e, he, hes, heq⟩ := residual_uniform
    (fun j i => vectorFeature t (u i) (b i) (a i) j) (fun g => (N g).vectorRow) p
    (fun g x i => (N g).direction t (b i) (a i) (u i) x)
    (fun g x i => (N g).quadratic t (u i) x) (fun g => (N g).reference t) Δ Λ hp
    (fun g x _ => (N g).quadratic_nonneg ht x)
    (fun g x i => (N g).quadratic_le ht (hu i) (hu' i) x)
    (fun g x _ => (N g).reference_le ht x)
    (fun g x i => (N g).vector_pairing _ _ _ _ x)
    (fun g i => (hgap g i).nonneg (hu i) (hu' i))
    (fun g x i => (hgap g i).vector (hu i) (hu' i) x)
    hΛ hsum
  refine ⟨e, he, ?_, ?_⟩
  · rw [Fintype.card_sum, Nat.cast_add] at hes
    linarith
  · intro g i a'
    rw [direction_energy]
    exact heq g _ i

end Cerny.Phase.Rows
