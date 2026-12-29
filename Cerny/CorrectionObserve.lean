module

public import Cerny.RecordsObservation
public import Cerny.CorrectionLift

/-!
# S2. Retaining the labels with calibrated occupancy

The pointwise probability bound for each original label is needed only
on the exceptional part of the initial chart. All constants are explicit.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse

open Finset Cerny.Scale Cerny.Stat

variable {n : ℕ} {ι : Type*} {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
    {A : DFA ι (Fin n)} {B h : List ι} {d E L : ℕ}
    {τ q M p C : ℝ} {t : FiniteLaw Ω} {T : Ω → Finset (Fin n)}
    {e : FiniteLaw Λ} {V : Λ → List ι} {μ : Fin n → ℝ}

theorem observation_loss (z : Observation A B h d E L τ q M p C t T e V μ)
    (v : List ι) (hv : A.rank B - A.rank (h ++ v ++ B) ≤ d) :
    loss A (t.prod e) (lifted A T V) v ≤ p * (C + v.length) := by
  apply le_trans _ (z.loss v hv)
  have hm : mass (t.prod e) (lifted A T V) ≤ mass t T := by
    rw [mass, t.mean_prod]
    apply t.mean_mono
    intro i
    exact e.mean_le fun j => Nat.cast_le.mpr (A.card_act_le (T i) (V j))
  simp only [loss, FiniteLaw.mean_sub, A.act_append, lifted, mass] at hm ⊢
  exact sub_le_sub hm le_rfl

/-- S2(8). A retained set, together with the incidences of its observed mask. -/
theorem retain (z : Observation A B h d E L τ q M p C t T e V μ)
    {c a K D : ℝ} {U : Finset (Fin n)}
    (hτ : 0 < τ) (hq : 0 < q) (hc : 0 < c) (ha : 0 < a)
    (haq : 4 * a ≤ q * (1 - τ) - τ)
    (ht : ∀ i, T i ⊆ A.fullImage B)
    (hg : ∀ x ∈ U, ((graph U t T c x).card : ℝ) ≤ D) (hD : 0 ≤ D)
    (hM : M ≤ τ * K) (hK : K + d < (A.rank B : ℝ))
    (hU : ((A.fullImage B \ U).card : ℝ) *
      (((1 + τ) / q) / A.rank B + (n : ℝ) ^ (-12:ℝ)) ≤ a) :
    ∃ X ⊆ A.fullImage h, X.Nonempty ∧ ((A.fullImage h \ X).card : ℝ) ≤ K ∧
      Evidence X (t.prod e) (lifted A T V) (q * (1 - τ) - τ) (c * a) ((E + D) / a) := by
  classical
  let err := fun x => |occupancy (t.prod e) (lifted A T V) x - q * μ x|
  let H := A.fullImage h
  let X := H.filter fun x => err x ≤ τ
  have hs : X ⊆ H := filter_subset _ _
  have hk : ((H \ X).card : ℝ) ≤ K := by
    apply le_of_mul_le_mul_left _ hτ
    calc
      _ = ∑ _x ∈ H \ X, τ := by simp [mul_comm]
      _ ≤ ∑ x ∈ H \ X, err x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
        exact le_of_not_gt fun ht => hn (mem_filter.mpr ⟨hx, ht.le⟩)
      _ ≤ ∑ x, err x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun x _ _ => abs_nonneg _
      _ ≤ M := z.deviation
      _ ≤ _ := hM
  have hn : X.Nonempty := by
    have hr : (A.rank B : ℝ) ≤ (H.card : ℝ) + d := by
      have h0 : A.rank B ≤ A.rank h + d := by have := z.rank; omega
      exact_mod_cast h0
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sdiff_empty] at hk
    linarith only [hk, hr, hK]
  refine ⟨X, hs, hn, hk, lift_evidence A U t T e V (A.fullImage B) X
    hc ha haq ht hg hD ?_ ?_ ?_⟩
  · intro i
    exact Nat.cast_le.mpr ((card_le_card (sdiff_subset_sdiff hs (Subset.refl _))).trans
      (z.missing i))
  · intro x hx
    have hl := (abs_le.mp (show err x ≤ τ from (mem_filter.mp hx).2)).1
    have hm := mul_le_mul_of_nonneg_left (z.floor x (hs hx)) hq.le
    change q * (1 - τ) - τ ≤ occupancy _ _ _
    linarith only [hl, hm]
  · intro x hx
    have hμ : μ x ≤ (1 + τ) / q := by
      have hl := (abs_le.mp (show err x ≤ τ from (mem_filter.mp hx).2)).1
      have hp : occupancy (t.prod e) (lifted A T V) x ≤ 1 :=
        (t.prod e).prob_le_one _
      rw [le_div_iff₀ hq]
      linarith only [hp, hl]
    apply le_trans _ hU
    apply spill
    intro u _
    exact (z.prob u x).trans (add_le_add
      (div_le_div_of_nonneg_right hμ (Nat.cast_nonneg _)) le_rfl)

end Cerny.Sparse
