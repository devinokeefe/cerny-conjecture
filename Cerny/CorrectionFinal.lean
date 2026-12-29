module

public import Cerny.Correction
public import Cerny.CorrectionKernel

/-!
# Case B, Part 8. Finite contradiction

All costs and losses are explicit. The fan law, the chart estimates and
the simultaneous integral code are the inputs from Parts 5–7. This file
does not assume a common correction, an averaged-kernel comparison, or
a single choice of suffix adequate for the whole short basis.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ α Ω ι Λ Γ Ξ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Γ] [Fintype Ξ]
    {A : DFA α σ} {X Y₀ R : Finset σ}

/-- Word length budgets for the two independent returns, the insertion
prefix, the fan words and the auxiliary suffix. -/
structure ReturnLengths (C : Λ → List α) (G : Γ → List α) (h : Ξ → List α)
    (F L : ℕ) : Prop where
  first : ∀ j, (C j).length ≤ L
  prior : ∀ i, (h i).length ≤ L
  total : ∀ j i l, (C j).length + (h i).length + F + (pairedWord G C l).length ≤ L

/-- B8.4.13. One return gives a first short history, and protection
ensures a rank lower bound at each later word. -/
theorem history_of_return {v : List α} {L : ℕ} (hl : v.length ≤ L)
    (hx : A.fullImage v ⊆ X) (R : Finset σ) :
    ∃ S, History A (setRow R) X L S := by
  exact ⟨_, ⟨v, hl, rfl⟩, (pushRow_support v (by simp : rowSupport (setRow R) ⊆ R)).trans
    ((A.act_subset_fullImage R v).trans hx)⟩

theorem protected_rank {u : List α} {T : ℕ}
    (hp : A.Protected R T) (hu : u.length ≤ T) :
    R.card ≤ A.rank u :=
  ((A.card_act_eq_iff R u).mpr (hp u hu)).symm.trans_le
    (Finset.card_le_card (A.act_subset_fullImage R u))

variable {d : FiniteLaw Ω} {P : Cells Ω σ ι}
    {χ δ k H H₀ ε κ ρ β ξ ζ a δ₁ τ η H₁ : ℝ}
    {M D T L s F Δ J : ℕ} {V : Submodule ℝ (σ → ℝ)}
    {err : (σ → ℝ) → σ → ℝ}

/-- B8.4.14. Quantitative contradiction at a single size. In the notation
of the text, k bounds the chart multiplicities, H bounds the physical
terminal counts, H₀ bounds those from R and H₁ bounds the readout. -/
theorem contradiction_of_chart_code
    (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (hcode : IntegralCode X (History A (setRow R) X T) M err V)
    (hvis : VisibleReadout Y₀ (History A (setRow R) X T) err (P.kernel d χ) η H₁)
    (hy : Y₀ ⊆ X) (hm : M < R.card)
    (p : FiniteLaw Ξ) (h : Ξ → List α) (g : FiniteLaw Γ) (G : Γ → List α)
    (q : FiniteLaw Λ) (C : Λ → List α)
    (hlen : ReturnLengths C G h F L)
    (hbudget : (M^2 + 2) * L ≤ T) (hprot : A.Protected R (T + L))
    (hC : ∀ j, A.fullImage (C j) ⊆ X)
    (hloss : ∀ v : List α, v.length ≤ L → X.card - (A.act X v).card ≤ D)
    (hcap : ∀ v : List α, v.length ≤ L → ∀ x, counts A X v x ≤ k)
    (hqC : AtomBound q (fun j x => A.evalFrom x (C j)) a)
    (hins : ∀ u : List α, u.length ≤ F →
      (p.mean fun i => insertionDistance A g G (h i) u) ≤ ζ)
    (hcell : ∀ v : List α, v.length ≤ L → P.ReadCap d (counts A X v) k H ε)
    (hcellR : ∀ v : List α, v.length ≤ L → ∀ i t, P.read i t (counts A R v) ≤ H₀)
    (hr : P.Retention d χ δ) (hδ : 2 * δ ≤ χ)
    (hb : KernelBudget X.card (Fintype.card σ) (Fintype.card ι) χ δ k H ε κ ρ)
    (hs : 0 < s) (hF : Fintype.card σ ≤ F)
    (hfan : ∀ x y, x ≠ y → A.FanAt x y R s F)
    (ha : 0 ≤ a) (hδ₁ : 0 < δ₁) (hτ : 0 ≤ τ)
    (hη : 0 ≤ η) (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    (hκ : 0 ≤ κ) (hβ : 0 < β) (hξ : 0 < ξ) (hζ : 0 ≤ ζ)
    (htrim : (transportCost D (finrank ℝ V) M : ℝ) ≤ Δ * δ₁)
    (hmiss : (Fintype.card σ : ℝ) * (2 * β * κ + ρ) ≤ J * ξ)
    (hgap : SelectionGap M
      (((X \ Y₀).card + Δ) + (2 * D + J))
      (transportCost D (finrank ℝ V) M + ((X \ Y₀).card + Δ)) a δ₁ τ)
    (hsmall : ((finrank ℝ V + ((X \ Y₀).card + Δ) : ℕ) : ℝ) + (Fintype.card σ : ℝ) *
      scoreError M (H₀ / χ) (shiftError k H χ ξ β ζ)
        (η + H₁ * ((((X \ Y₀).card + Δ : ℕ) : ℝ) * a)) (2 * M * τ) s <
      (R.card : ℝ)) :
    False := by
  let B := pairedWord G C
  obtain ⟨j₀⟩ := q.exists_sample
  have hall (i : Ξ) (l : Γ × Λ) :
      (h i).length + F + (B l).length ≤ L := by
    have ht := hlen.total j₀ i l
    unfold B
    omega
  have hcl (i : Ξ) (u : List α) (hu : u.length ≤ F) (l : Γ × Λ) :
      P.ReadCap d (counts A X (h i ++ u ++ B l)) k H ε := by
    apply hcell
    simp only [List.length_append]
    have := hall i l
    omega
  obtain ⟨i, Z₀, hz, hsize, hshift⟩ := hb.exists_stable hr p h g G q C F
    (fun i => hcap _ (hlen.prior i)) hcl hins hβ hξ.le hκ
  have hJ : (A.act X (h i) \ Z₀).card ≤ J :=
    Nat.cast_le.mp (le_of_mul_le_mul_right (hsize.trans hmiss) hξ)
  have hsel := hgap.mono ha hδ₁.le hτ le_rfl
    (Nat.add_le_add_left (Nat.add_le_add_left hJ (2 * D)) _) le_rfl
  have hB (l : Γ × Λ) : A.fullImage (B l) ⊆ X :=
    (A.fullImage_append_subset (G l.1) (C l.2)).trans (hC l.2)
  have hBL (l : Γ × Λ) : (B l).length ≤ L := by have := hall i l; omega
  have htotal (j : Λ) (l : Γ × Λ) :
      (C j).length + (h i).length + Fintype.card σ + (B l).length ≤ L := by
    have ht := hlen.total j i l
    unfold B
    omega
  have hpres : A.Protected R (T + (h i).length) :=
    fun w hw => hprot w (hw.trans (Nat.add_le_add_left (hlen.prior i) T))
  have hshift₀ : 0 ≤ shiftError k H χ ξ β ζ := by
    have hk := hb.k_nonneg
    have hh := hb.cap_nonneg
    have hc := hr.pos
    unfold shiftError
    positivity
  have hmain := rank_bound_of_visible_code hconn hsync hcode hvis hy hm
    q C (g.prod q) B (h i)
    (history_of_return (hlen.first j₀) (hC j₀) R) hbudget hpres
    (fun j => ⟨hlen.first j, (A.act_subset_fullImage _ _).trans (hC j)⟩)
    hB htotal (fun j => hloss _ (hlen.first j))
    (fun l => hloss _ (by rw [List.length_append]; have := hall i l; omega))
    (hloss _ (hlen.prior i))
    hqC (AtomBound.prepend A g q G C hqC) ha hδ₁ hτ hη hH₁
    (div_nonneg hH₀ hr.pos.le) hshift₀ htrim hsel
    (fun l => Nat.cast_le.mpr (protected_rank hprot ((hBL l).trans (Nat.le_add_left _ _))))
    hs hF hz (fun x _ y _ => hfan x y)
    (P.kernel_nonneg d hr.pos.le) (P.kernel_diag_half hr hδ)
    (meanKernel_protected hr hH₀ (g.prod q) B (fun l => hcellR _ (hBL l)))
    hshift
  exact (not_lt_of_ge hmain) hsmall

end Cerny
