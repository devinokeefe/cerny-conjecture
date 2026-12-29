module

public import Cerny.PhaseDisplacement
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.EquivFin

/-!
# B.4. Concentration and sampling two distinct choices

Choose a uniform member of the stable subfamily and its image under a
fixed permutation without fixed points. This makes the choices in each
slot distinct while preserving both one-dimensional distributions.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Sampling

open Finset Real

variable {Q : Type*} [Fintype Q]
    {K A δ L : ℝ} {F : Finset (Q → Q)} {w : Q → Q → ℝ}

/-- B.4.21. One-sided tail in either direction, in unnormalized units. -/
theorem Stable.tail (h : Stable K F) (hK : 0 ≤ K) (hw : EnergyBound F w A)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hgap : 4 * K * A * (1 + L) < δ ^ 2)
    {s : ℝ} (hs : s ^ 2 = 1) :
    ∑ f ∈ F, flag (δ < s * (observable w f - center F w)) ≤ exp (-L) * F.card := by
  classical
  let C := F.filter fun f => δ < s * (observable w f - center F w)
  have hcount : ∑ f ∈ F, flag (δ < s * (observable w f - center F w)) = C.card := by
    simp [flag, C]
  rw [hcount]
  by_contra! hbad
  have hc : 0 < (C.card : ℝ) := lt_of_le_of_lt (by positivity) hbad
  have hC : C ⊆ F := filter_subset _ _
  have hc' := card_pos.mp (Nat.cast_pos.mp hc)
  have hf : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hc'.mono hC))
  have hlog : log ((F.card : ℝ) / C.card) ≤ L := by
    apply (Real.log_le_iff_le_exp (div_pos hf hc)).mpr
    rw [Real.exp_neg, inv_mul_eq_div] at hbad
    rw [div_le_iff₀ hc, mul_comm]
    exact (div_lt_iff₀ (Real.exp_pos _)).mp hbad |>.le
  have hmean : C.card * δ ≤ s * ∑ f ∈ C, (observable w f - center F w) := by
    rw [mul_sum]
    simpa using sum_le_sum (s := C) fun f hf => (mem_filter.mp hf).2.le
  have hl := pow_le_pow_left₀ (show (0 : ℝ) ≤ C.card * δ by positivity) hmean 2
  rw [mul_pow, mul_pow, hs, one_mul, mul_comm _ (δ ^ 2)] at hl
  have hu := h.displacement hK hc' hC hw hA
  have hv := mul_le_mul_of_nonneg_left (add_le_add_right hlog 1)
    (show (0 : ℝ) ≤ 4 * K * A by positivity)
  exact (not_lt_of_ge (hl.trans hu))
    (mul_lt_mul_of_pos_right (hv.trans_lt hgap) (by positivity))

lemma flag_union {P R S : Prop} (h : P → R ∨ S) :
    flag P ≤ flag R + flag S := by
  by_cases hp : P
  · rw [flag_of_true hp]
    rcases h hp with hr | hs
    · rw [flag_of_true hr]
      linarith [flag_nonneg S]
    · rw [flag_of_true hs]
      linarith [flag_nonneg R]
  · rw [flag_of_false hp]
    exact add_nonneg (flag_nonneg _) (flag_nonneg _)

theorem Stable.abs_tail (h : Stable K F) (hK : 0 ≤ K) (hw : EnergyBound F w A)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hgap : 4 * K * A * (1 + L) < δ ^ 2) :
    ∑ f : F, flag (δ < |observable w f - center F w|) ≤
      2 * exp (-L) * Fintype.card F := by
  rw [sum_coe_sort F (fun f => flag (δ < |observable w f - center F w|)),
    Fintype.card_coe, mul_assoc, two_mul]
  have h₁ := h.tail hK hw hA hδ hgap (s := 1) (by norm_num)
  have h₂ := h.tail hK hw hA hδ hgap (s := -1) (by norm_num)
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  exact sum_le_sum fun f _ => flag_union (by simp [lt_abs])

private lemma rotate_ne {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    finRotate _ x ≠ x := by
  cases n with
  | zero => omega
  | succ k =>
    intro he
    have hv := congrArg Fin.val he
    rw [coe_finRotate] at hv
    split at hv
    · next hx => rw [hx, Fin.val_last] at hv; omega
    · omega

/-- Distinct choices cost no extra event. -/
theorem exists_derangement (X : Type*) [Fintype X] (hc : 2 ≤ Fintype.card X) :
    ∃ ρ : Equiv.Perm X, ∀ x, ρ x ≠ x := by
  let e := Fintype.equivFin X
  refine ⟨e.trans ((finRotate _).trans e.symm), ?_⟩
  intro x he
  apply rotate_ne hc (e x)
  simpa using congrArg e he

/-- B.4.22. The bound holds for any permutation, so it holds for a
fixed-point-free pairing in particular. -/
theorem Stable.pair_tail (h : Stable K F) (hK : 0 ≤ K) (hw : EnergyBound F w A)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hgap : 4 * K * A * (1 + L) < δ ^ 2)
    (ρ : Equiv.Perm F) :
    ∑ f : F, flag (2 * δ < |observable w f - observable w (ρ f)|) ≤
      4 * exp (-L) * Fintype.card F := by
  let c (f : F) := flag (δ < |observable w f - center F w|)
  have hs : ∑ f : F, c f ≤ 2 * exp (-L) * Fintype.card F :=
    h.abs_tail hK hw hA hδ hgap
  calc
    _ ≤ ∑ f : F, (c f + c (ρ f)) := by
      apply sum_le_sum
      intro f _
      apply flag_union
      intro hf
      by_contra! hb
      linarith [abs_sub_le (observable w f) (center F w) (observable w (ρ f)),
        abs_sub_comm (center F w) (observable w (ρ f)), hb.1, hb.2]
    _ ≤ _ := by
      rw [sum_add_distrib, Equiv.sum_comp ρ c]
      linarith

end Cerny.Phase.Sampling
