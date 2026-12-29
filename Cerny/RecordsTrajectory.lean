module

public import Cerny.RecordsLowVisits
public import Cerny.RecordsPathLaw

/-!
# S2. One path giving a common lower bound at all its outputs

The number of visits to small coordinates is controlled simultaneously
for all initial states. The output law uses an independent first mixer
and then a uniform suffix of the selected path.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart

universe u

variable {n : ℕ} {ι : Type u} {Ω : Type} [Fintype Ω]
    {A : DFA ι (Fin n)} {B : List ι} {p : FiniteLaw Ω} {W : Ω → List ι}
    {H b d d₀ K ℓ : ℕ} {α δ τ : ℝ}

private theorem allowance {a : ℕ} (hτ : 0 ≤ τ)
    (hk : 4 ≤ K * τ) (ha : K * a ≤ 2 * ℓ) :
    (ℓ : ℝ) * (1 - τ) ≤ (ℓ - (a : ℝ)) * (1 - τ / 2) := by
  have h : (K : ℝ) * a ≤ 2 * ℓ := by exact_mod_cast ha
  have ha0 : 0 ≤ (a : ℝ) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left h hτ, mul_le_mul_of_nonneg_right hk ha0,
    mul_nonneg ha0 hτ]

namespace FullInput

variable (f : FullInput A B H b d d₀ α δ p W)

include f

theorem trajectory (hτ : 0 < τ) (hk : 4 ≤ K * τ)
    (hsmall : (2 : ℝ)^K * (8 * (d₀ : ℝ)) ≤ A.rank B * τ)
    (hn : n ≤ 2 ^ ℓ) :
    let G := fun i => W i ++ B
    ∃ is : List Ω, is.length = ℓ ∧
      ∀ y ∈ A.fullImage (pathWord G is),
        (is.length : ℝ) * (1 - τ) ≤ translateSum A (referenceRow A B p W) (pathTerms [] G is) y := by
  intro G
  let μ := referenceRow A B p W
  let bad := fun y => 1 * A.pushRow [] μ y < 1 - τ / 2
  let F := fun i y => A.evalFrom y (G i)
  have hb (x : Fin n) : (2 : ℝ)^K * p.prob (fun i => bad (F i x)) ≤ 1 := by
    simp only [bad, DFA.pushRow_nil, one_mul]
    exact f.low_prob hτ hsmall x
  obtain ⟨is, hl, h⟩ := trajectory_choice p F bad hb ((Fintype.card_fin n).trans_le hn)
  refine ⟨is, hl, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := A.mem_fullImage.mp hy
  have hpath := trajectory_lower A (τ := τ) (show (0:ℝ) ≤ 1 by norm_num)
    (show ∀ y, 0 ≤ μ y from fun _ => reference_nonneg _) [] G is x
  exact (allowance hτ.le hk (hl.symm ▸ h x)).trans (hpath.trans_eq (one_mul _))

theorem trajectory_law (hτ : 0 < τ) (hk : 4 ≤ K * τ)
    (hsmall : (2 : ℝ)^K * (8 * (d₀ : ℝ)) ≤ A.rank B * τ)
    (hn : n ≤ 2 ^ ℓ) (hℓ : 0 < ℓ) :
    let G := fun i => W i ++ B
    ∃ is : List Ω, is.length = ℓ ∧
      ∃ ht : 0 < (pathTerms [] G is).length,
        ∀ y ∈ A.fullImage (pathWord G is), 1 - τ ≤
          meanCounts A (A.fullImage B) (p.prod (suffixLaw (pathTerms [] G is) ht))
            (fun i => G i.1 ++ (pathTerms [] G is).get i.2) y := by
  intro G
  obtain ⟨is, hl, h⟩ := f.trajectory hτ hk hsmall hn
  let ts := pathTerms [] G is
  have ht : 0 < ts.length := (length_pathTerms [] G is).symm ▸ (hl.symm ▸ hℓ)
  refine ⟨is, hl, ht, ?_⟩
  intro y hy
  have hu := h y hy
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr ht)
  rw [← suffix_average A B p W ts ht, show ts.length = is.length from length_pathTerms [] G is]
  exact hu

end FullInput

end Cerny.Scale
