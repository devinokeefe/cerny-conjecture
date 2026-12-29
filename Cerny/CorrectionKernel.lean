module

public import Cerny.CorrectionShift

/-!
# Case B, §8.2. Comparison at a single fixed image

This module combines all the averaged-kernel estimates. The input law for
the whole-map comparison is shared by all insertions. The cap is used
separately for each prefix, including its realization of the final return.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ α Ω ι Λ Γ Ξ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Γ] [Fintype Ξ]
    {X : Finset σ} {A : DFA α σ}
    {d : FiniteLaw Ω} {F : Cells Ω σ ι} {χ δ k H ε κ ρ β ξ ζ : ℝ}

/-- The suffix obtained by independent concatenation. -/
def pairedWord (G : Γ → List α) (C : Λ → List α) (jk : Γ × Λ) : List α :=
  G jk.1 ++ C jk.2

/-- The full ℓ¹ error for a row at the selected image. -/
def shiftError (k H χ ξ β ζ : ℝ) : ℝ :=
  2 * (ξ + k / β^2 * (k * (ζ * (H / χ)))) + ξ

/-- B8.2.28. Weighted shift test using independent copies of the return.
In the insertion estimate, ζ is the full ℓ¹ distance, twice the TV distance. -/
theorem KernelBudget.weighted_shift
    (hb : KernelBudget X.card (Fintype.card σ) (Fintype.card ι) χ δ k H ε κ ρ)
    (hr : F.Retention d χ δ)
    (p : FiniteLaw Ξ) (h : Ξ → List α) (g : FiniteLaw Γ) (G : Γ → List α)
    (q : FiniteLaw Λ) (C : Λ → List α) (u : List α)
    (hcap : ∀ i x, counts A X (h i) x ≤ k)
    (hleft : ∀ i j, F.ReadCap d (counts A X (h i ++ pairedWord G C j)) k H ε)
    (hright : ∀ i j, F.ReadCap d (counts A X (h i ++ u ++ pairedWord G C j)) k H ε)
    (hins : (p.mean fun i => insertionDistance A g G (h i) u) ≤ ζ) (x : σ) :
    let K := meanKernel A (g.prod q) (pairedWord G C) (F.kernel d χ)
    ∑ y, pairMass p (fun i => counts A X (h i)) x y *
      |K x y - K (A.evalFrom x u) (A.evalFrom y u)| ≤ k * (ζ * (H / χ)) := by
  unfold pairedWord
  rw [meanKernel_prod]
  refine pairMass_comparison A p h g G u X x
    (fun a b => q.mean_nonneg (fun _ => F.kernel_nonneg d hr.pos.le _ _))
    (div_nonneg hb.cap_nonneg hr.pos.le) hb.k_nonneg (fun i => hcap i x) ?_ ?_ hins
  · intro i j z
    apply meanKernel_always hr hb.cap_nonneg q C (h i ++ G j) _ z
    intro l m t
    rw [List.append_assoc]
    exact (hleft i (j, l)).always m t
  · intro i j z
    apply meanKernel_always hr hb.cap_nonneg q C (h i ++ u ++ G j) _ z
    intro l m t
    rw [List.append_assoc]
    exact (hright i (j, l)).always m t

/-- B8.2.29. Find h₀, then one subset of its image working for every
insertion. The lost cardinality and full row error are explicit. -/
theorem KernelBudget.exists_stable
    (hb : KernelBudget X.card (Fintype.card σ) (Fintype.card ι) χ δ k H ε κ ρ)
    (hr : F.Retention d χ δ)
    (p : FiniteLaw Ξ) (h : Ξ → List α) (g : FiniteLaw Γ) (G : Γ → List α)
    (q : FiniteLaw Λ) (C : Λ → List α) (L : ℕ)
    (hcap : ∀ i x, counts A X (h i) x ≤ k)
    (hcell : ∀ i (u : List α), u.length ≤ L → ∀ j,
      F.ReadCap d (counts A X (h i ++ u ++ pairedWord G C j)) k H ε)
    (hins : ∀ u : List α, u.length ≤ L →
      (p.mean fun i => insertionDistance A g G (h i) u) ≤ ζ)
    (hβ : 0 < β) (hξ : 0 ≤ ξ) (hκ : 0 ≤ κ) :
    let K := meanKernel A (g.prod q) (pairedWord G C) (F.kernel d χ)
    ∃ (i : Ξ) (Z₀ : Finset σ), Z₀ ⊆ A.act X (h i) ∧
      (A.act X (h i) \ Z₀).card * ξ ≤ (Fintype.card σ : ℝ) * (2 * β * κ + ρ) ∧
      ∀ x ∈ Z₀, ∀ u : List α, u.length ≤ L →
        ∑ y ∈ A.act X (h i), |K x y - K (A.evalFrom x u) (A.evalFrom y u)| ≤
          shiftError k H χ ξ β ζ := by
  let K := meanKernel A (g.prod q) (pairedWord G C) (F.kernel d χ)
  have hK (x y : σ) : 0 ≤ K x y :=
    (g.prod q).mean_nonneg fun _ => F.kernel_nonneg d hr.pos.le _ _
  have hsym (x y : σ) : K x y = K y x := by
    unfold K meanKernel
    exact congrArg (g.prod q).mean (funext fun _ => F.kernel_symm _ _ _ _)
  have hleft (i : Ξ) (j : Γ × Λ) :
      F.ReadCap d (counts A X (h i ++ pairedWord G C j)) k H ε := by
    simpa only [List.append_nil] using hcell i [] (Nat.zero_le _) j
  refine exists_stable_image p h hβ hξ hκ hcap hK hsym
    (fun i => hb.mean_row hr (g.prod q) (pairedWord G C) _ (hleft i))
    (fun i => hb.mean_deficit hr (g.prod q) (pairedWord G C) _ (hleft i)) ?_ ?_
  · intro i u hu x
    have ht := hb.mean_row hr (g.prod q) (pairedWord G C)
      (h i ++ u) (hcell i u hu) (A.evalFrom x u)
    simpa only [counts_pairing, DFA.evalFrom_of_append, K] using ht
  · intro x u hu
    exact hb.weighted_shift hr p h g G q C u hcap hleft (fun i => hcell i u hu)
      (hins u hu) x

end Cerny
