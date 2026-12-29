module

public import Cerny.CorrectionFinal
public import Cerny.CodeSparse

/-!
# Case B, §§7–8. Physical contradiction with explicit budgets

The code budget and the extension budget refer to a priori bounds, so
neither needs to name the subspace, correction or visible set chosen by
the approximation argument.
-/

@[expose] public section
noncomputable section

namespace Cerny

/-- Numeric inputs for a common correction after choosing a kernel. -/
structure ExtensionBudget (n r D U d M Δ J T L s F : ℕ)
    (χ δ k H H₀ κ ρ β ξ ζ a δ₁ τ η H₁ : ℝ) : Prop where
  mass : M < r
  length : (M ^ 2 + 2) * L ≤ T
  diagonal : 2 * δ ≤ χ
  branches : 0 < s
  route : n ≤ F
  atom : 0 ≤ a
  trim_rate : 0 < δ₁
  failure : 0 ≤ τ
  measurement : 0 ≤ η
  protected_cap : 0 ≤ H₀
  readout : 0 ≤ H₁
  mean : 0 ≤ κ
  threshold : 0 < β
  tolerance : 0 < ξ
  insertion : 0 ≤ ζ
  trim : (transportCost D d M : ℝ) ≤ Δ * δ₁
  missed : (n : ℝ) * (2 * β * κ + ρ) ≤ J * ξ
  gap : SelectionGap M ((U + Δ) + (2 * D + J))
    (transportCost D d M + (U + Δ)) a δ₁ τ
  small : ((d + (U + Δ) : ℕ) : ℝ) + (n : ℝ) *
    scoreError M (H₀ / χ) (shiftError k H χ ξ β ζ)
      (η + H₁ * (((U + Δ : ℕ) : ℝ) * a)) (2 * M * τ) s < (r : ℝ)

variable {χ δ k H H₀ ε κ ρ β ξ ζ a δ₁ τ η H₁ : ℝ}
    {M D T L s F Δ J U : ℕ}

/-- B8.4.15. Decreasing the dimension or the number of invisible
coordinates preserves all the budgets. -/
theorem ExtensionBudget.mono {n r d d' U' : ℕ}
    (h : ExtensionBudget n r D U d M Δ J T L s F χ δ k H H₀ κ ρ β ξ ζ a δ₁ τ η H₁)
    (hd : d' ≤ d) (hu : U' ≤ U) (hc : 0 < χ) (hk : 0 ≤ k) (hH : 0 ≤ H) :
    ExtensionBudget n r D U' d' M Δ J T L s F χ δ k H H₀ κ ρ β ξ ζ a δ₁ τ η H₁ := by
  have hcost : transportCost D d' M ≤ transportCost D d M :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)) _
  have hu' := Nat.add_le_add_right hu Δ
  refine ⟨h.mass, h.length, h.diagonal, h.branches, h.route, h.atom, h.trim_rate,
    h.failure, h.measurement, h.protected_cap, h.readout, h.mean, h.threshold, h.tolerance,
    h.insertion, (Nat.cast_le.mpr hcost).trans h.trim, h.missed, h.gap.mono h.atom
      h.trim_rate.le h.failure le_rfl (Nat.add_le_add_right hu' _) (Nat.add_le_add hcost hu'),
    ?_⟩
  have hshift : 0 ≤ shiftError k H χ ξ β ζ := by
    have := h.insertion
    have := h.threshold
    have := h.tolerance
    unfold shiftError
    positivity
  refine lt_of_le_of_lt (add_le_add (Nat.cast_le.mpr (Nat.add_le_add hd hu'))
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))) h.small
  refine scoreError_mono (Nat.cast_nonneg M) le_rfl
    (div_nonneg h.protected_cap hc.le) hshift
    (add_nonneg h.measurement (mul_nonneg h.readout (mul_nonneg (Nat.cast_nonneg _) h.atom)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu') h.atom) h.readout)) ?_
  exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h.failure


variable {σ α Ω Λ Γ Ξ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype Ω] [Fintype Λ] [Fintype Γ] [Fintype Ξ]
    {A : DFA α σ} {X Y : Finset σ} {w ℓ : List α}
    {d : FiniteLaw Ω} {W : Ω → List α}
    {K J₀ P Q m l r : ℕ} {p₀ γ θ ζ₀ κ₀ A₀ B : ℝ}

/-- B8.4.16a. This form only needs mask control and protection through
the specified short horizon. -/
theorem contradiction_of_physical_local
    (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (hprot : A.Protected (A.fullImage w) (T + L))
    (hsize : ∀ y ∈ Y, (fibre A ℓ y).card ≤ K)
    (hW : ∀ i, (W i).length ≤ L)
    (hm : MaskConditions (Cells.physical A W ℓ Y) X
      (History A (setRow (A.fullImage w)) X T) A₀)
    (hsparse : SparseLaw A d W K γ)
    (hr : (Cells.physical A W ℓ Y).Retention d χ δ)
    (p : FiniteLaw Ξ) (h : Ξ → List α) (g : FiniteLaw Γ) (G : Γ → List α)
    (q : FiniteLaw Λ) (C : Λ → List α)
    (hlen : ReturnLengths C G h F L)
    (hC : ∀ j, A.fullImage (C j) ⊆ X)
    (hloss : ∀ v : List α, v.length ≤ L → X.card - (A.act X v).card ≤ D)
    (hcap : ∀ v : List α, v.length ≤ L + L → ∀ x, counts A X v x ≤ k)
    (hrisk : ∀ v : List α, v.length ≤ L →
      d.prob (fun i => ∃ t ∈ Y, k < ∑ x ∈ fibre A ℓ t, counts A X (v ++ W i) x) ≤ ε)
    (hqC : AtomBound q (fun j x => A.evalFrom x (C j)) a)
    (hins : ∀ u : List α, u.length ≤ F →
      (p.mean fun i => insertionDistance A g G (h i) u) ≤ ζ)
    (hfan : ∀ x y, x ≠ y → A.FanAt x y (A.fullImage w) s F)
    (hb : KernelBudget X.card (Fintype.card σ) Y.card χ δ k (K * k) ε κ ρ)
    (hc : CodeBudget (Fintype.card σ) (2 * D) J₀ P Q U m l r M χ δ γ θ ζ₀ κ₀ (K * k) A₀ B)
    (he : ExtensionBudget (Fintype.card σ) (A.rank w) D U (r + 1) M Δ J T L s F
      χ δ k (K * k) K κ ρ β ξ ζ a δ₁ τ (readingError χ δ γ θ A₀ (2 * B)) ((K * k + 1) / χ)) :
    False := by
  let Z := Cells.physical A W ℓ Y
  have hLT : L ≤ T := (Nat.le_mul_of_pos_left L (by omega : 0 < M^2 + 2)).trans he.length
  have hlenW (v : List α) (hv : v.length ≤ L) (i : Ω) :
      (v ++ W i).length ≤ L + L := by
    rw [List.length_append]
    exact Nat.add_le_add hv (hW i)
  have hcell (v : List α) (hv : v.length ≤ L) :
      Z.ReadCap d (counts A X v) k (K * k) ε := by
    refine ⟨fun i t => physical_read_le hb.k_nonneg hsize (hcap _ (hlenW v hv i)) t,
      (d.prob_mono ?_).trans (hrisk v hv)⟩
    rintro i ⟨t, ht⟩
    exact ⟨t.val, t.property, ht.trans_eq (physical_read_counts A W Y X v ℓ i t)⟩
  have hcellR (v : List α) (hv : v.length ≤ L) (i : Ω) (t : ↥Y) :
      Z.read i t (counts A (A.fullImage w) v) ≤ K :=
    physical_read_protected hsize hprot
      ((hlenW v hv i).trans (Nat.add_le_add_right hLT L)) t
  have hX : ∀ i t, Z.read i t (setRow X) ≤ K * k := by
    simpa only [counts, DFA.pushRow_nil] using (hcell [] (Nat.zero_le _)).always
  obtain ⟨E, hE, hs⟩ := hsparse.physical hsize (fun i => hloss _ (hW i))
  obtain ⟨V, Y₀, err, hy, hu, hd, hcode, hvis⟩ := hc.visible hr hs hE hX hm
  have b := he.mono hd hu hr.pos hb.k_nonneg hb.cap_nonneg
  exact contradiction_of_chart_code hconn hsync hcode hvis hy b.mass
    p h g G q C hlen b.length hprot hC hloss
    (fun v hv => hcap v (hv.trans (Nat.le_add_right L L)))
    hqC hins hcell hcellR hr b.diagonal
    (by rw [Fintype.card_coe]; exact hb) b.branches b.route hfan b.atom b.trim_rate b.failure
    b.measurement b.protected_cap b.readout b.mean b.threshold b.tolerance b.insertion
    b.trim b.missed b.gap b.small

/-- B8.4.16. At a single size, the physical hypotheses and three
numerical budgets rule out a priced witness. -/
theorem contradiction_of_physical
    (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (hp : A.PriceMinimizer p₀ w) (hp₀ : 0 ≤ p₀)
    (hprotect : p₀ * ((T + L : ℕ) : ℝ) < 1)
    (hY : Y ⊆ A.fullImage ℓ) (hsize : ∀ y ∈ Y, (fibre A ℓ y).card ≤ K)
    (hW : ∀ i, (W i).length ≤ L)
    (hcost : ∀ v : List α, v.length ≤ T → ∀ i,
      (A.rank ℓ : ℝ) - A.rank w + 2 * (p₀ * (v ++ W i ++ ℓ).length) ≤ A₀)
    (hsparse : SparseLaw A d W K γ)
    (hr : (Cells.physical A W ℓ Y).Retention d χ δ)
    (p : FiniteLaw Ξ) (h : Ξ → List α) (g : FiniteLaw Γ) (G : Γ → List α)
    (q : FiniteLaw Λ) (C : Λ → List α)
    (hlen : ReturnLengths C G h F L)
    (hC : ∀ j, A.fullImage (C j) ⊆ X)
    (hloss : ∀ v : List α, v.length ≤ L → X.card - (A.act X v).card ≤ D)
    (hcap : ∀ v : List α, v.length ≤ L + L → ∀ x, counts A X v x ≤ k)
    (hrisk : ∀ v : List α, v.length ≤ L →
      d.prob (fun i => ∃ t ∈ Y, k < ∑ x ∈ fibre A ℓ t, counts A X (v ++ W i) x) ≤ ε)
    (hqC : AtomBound q (fun j x => A.evalFrom x (C j)) a)
    (hins : ∀ u : List α, u.length ≤ F →
      (p.mean fun i => insertionDistance A g G (h i) u) ≤ ζ)
    (hfan : ∀ x y, x ≠ y → A.FanAt x y (A.fullImage w) s F)
    (hb : KernelBudget X.card (Fintype.card σ) Y.card χ δ k (K * k) ε κ ρ)
    (hc : CodeBudget (Fintype.card σ) (2 * D) J₀ P Q U m l r M χ δ γ θ ζ₀ κ₀ (K * k) A₀ B)
    (he : ExtensionBudget (Fintype.card σ) (A.rank w) D U (r + 1) M Δ J T L s F
      χ δ k (K * k) K κ ρ β ξ ζ a δ₁ τ (readingError χ δ γ θ A₀ (2 * B)) ((K * k + 1) / χ)) :
    False := by
  have hprot := hp.protected_image hp₀ hprotect
  have hm := Cells.masks_of_terminal_price W X hY hp
    (fun u hu => hprot u (hu.trans (Nat.le_add_right T L))) hcost
  exact contradiction_of_physical_local hconn hsync hprot hsize hW hm hsparse hr p h g G q C
    hlen hC hloss hcap hrisk hqC hins hfan hb hc he

end Cerny
