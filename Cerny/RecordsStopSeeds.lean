module

public import Cerny.FiniteLaw
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Positivity

/-!
# Common selector. Independent seed labels

Every coordinate is sampled with the same prescribed probability.
The formulas below hold for every fixed subset, independently of
how the later merger word is chosen from the sampled labels.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan.Seeds

variable {n : ℕ} {τ : ℝ}

def marked (f : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun x => f x

@[simp] theorem mem_marked {x : Fin n} {f : Fin n → Bool} :
    x ∈ marked f ↔ f x = true := by simp [marked]

def mass (τ : ℝ) (b : Bool) : ℝ := if b then τ else 1 - τ

def law (n : ℕ) (hτ : 0 ≤ τ) (hu : τ ≤ 1) : FiniteLaw (Fin n → Bool) where
  wt f := ∏ x, mass τ (f x)
  nonneg _ := Finset.prod_nonneg fun _ _ => by unfold mass; split <;> linarith
  sum_eq_one := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ b => mass τ b)]
    simp [mass]

theorem probability (hτ : 0 ≤ τ) (hu : τ ≤ 1) (S : Finset (Fin n)) :
    (law n hτ hu).prob (fun f => S ⊆ marked f) = τ ^ S.card := by
  let g (x : Fin n) (b : Bool) := mass τ b * flag (x ∈ S → b = true)
  have hg (x : Fin n) : ∑ b, g x b = if x ∈ S then τ else 1 := by
    by_cases h : x ∈ S <;> simp [g, mass, h, flag]
  have hf (f : Fin n → Bool) : (law n hτ hu).wt f * flag (S ⊆ marked f) =
      ∏ x, g x (f x) := by
    simp only [law, g, Finset.prod_mul_distrib]
    congr 1
    by_cases h : S ⊆ marked f
    · rw [flag_of_true h]
      exact (Finset.prod_eq_one fun x _ => flag_of_true
        (show x ∈ S → f x = true from fun hx => mem_marked.mp (h hx))).symm
    obtain ⟨x, hx, hmiss⟩ := Finset.not_subset.mp h
    rw [flag_of_false h]
    exact (Finset.prod_eq_zero (Finset.mem_univ x)
      (flag_of_false (fun hh => hmiss (mem_marked.mpr (hh hx))))).symm
  unfold FiniteLaw.prob FiniteLaw.mean
  simp_rw [hf]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) g]
  simp_rw [hg]
  rw [← Finset.prod_filter]
  simp

theorem mean_size (n : ℕ) (hτ : 0 ≤ τ) (hu : τ ≤ 1) :
    (law n hτ hu).mean (fun f => ((marked f).card : ℝ)) = n * τ := by
  have he (f : Fin n → Bool) : ((marked f).card : ℝ) =
      ∑ x, flag ({x} ⊆ marked f) := by
    simp only [Finset.singleton_subset_iff, mem_marked]
    have hh (x : Fin n) : flag (f x = true) = if f x then 1 else 0 := by
      cases he : f x <;> simp [flag]
    simp only [hh]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [he]
  rw [FiniteLaw.mean_sum (law n hτ hu) Finset.univ (fun x f => flag ({x} ⊆ marked f))]
  change (∑ x, (law n hτ hu).prob (fun f => {x} ⊆ marked f)) = _
  simp only [probability, Finset.card_singleton, pow_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Cerny.Rowan.Seeds
