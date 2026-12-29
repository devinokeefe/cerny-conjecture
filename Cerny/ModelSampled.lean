module

public import Cerny.FourRank
public import Cerny.PhaseModelPowers

/-!
# Sampling an information set in the common linear model

Each additional independent coordinate removes one remaining
dimension whenever it meets the support of the residual space.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Finset Four Module

variable {n : ℕ} [NeZero n]

private def defect (U : Submodule ℚ (Fin n → ℚ)) (S : Finset (Fin n)) : ℝ :=
  finrank ℚ (spaceOn U Sᶜ)

private theorem defect_one (U : Submodule ℚ (Fin n → ℚ)) (c : ℝ)
    (f : Fin n → Fin n) (S : Finset (Fin n)) (hc : 1 ≤ c*n)
    (hf : carrier U ⊆ univ.image f)
    (hd : ∀ T : Finset (Fin n), (finrank ℚ (spaceOn U T) : ℝ) ≤ c*T.card) :
    (FiniteLaw.uniformOn univ univ_nonempty).mean
      (fun x => defect U (insert (f x) S)) ≤ defect U S * (1-1/(c*n)) := by
  let V := spaceOn U Sᶜ
  let Z := univ.filter fun x => f x ∈ carrier V
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcn : 0 < c*n := lt_of_lt_of_le zero_lt_one hc
  have hc' : 0 < c := pos_of_mul_pos_left hcn hn.le
  have hcov : carrier V ⊆ Z.image f := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hf (carrier_mono (spaceOn_le ..) hy))
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  have hv : V ≤ spaceOn U (carrier V) :=
    fun b hb => mem_spaceOn.mpr ⟨spaceOn_le _ _ hb,supp_carrier hb⟩
  have hsize : defect U S ≤ c*Z.card :=
    (Nat.cast_le.mpr (Submodule.finrank_mono hv)).trans ((hd _).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        ((card_le_card hcov).trans card_image_le)) hc'.le))
  have hstep (x : Fin n) : defect U (insert (f x) S) +
      (if f x ∈ carrier V then 1 else 0) ≤ defect U S := by
    have hle : spaceOn U (insert (f x) S)ᶜ ≤ V :=
      spaceOn_mono U (compl_le_compl (subset_insert _ _))
    split
    · rename_i hx
      obtain ⟨b,hb,hne⟩ := mem_carrier.mp hx
      have hlt : spaceOn U (insert (f x) S)ᶜ < V := by
        refine lt_of_le_not_ge hle (fun hge => ?_)
        exact (mem_compl.mp ((mem_spaceOn.mp (hge hb)).2 (mem_supp.mpr hne)))
          (mem_insert_self ..)
      unfold defect
      exact_mod_cast Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt hlt)
    · rw [add_zero]
      exact Nat.cast_le.mpr (Submodule.finrank_mono hle)
  let d : FiniteLaw (Fin n) := FiniteLaw.uniformOn univ univ_nonempty
  have hs := d.mean_le (f := fun x => defect U (insert (f x) S) +
    (if f x ∈ carrier V then 1 else 0)) hstep
  rw [FiniteLaw.mean_add] at hs
  have hz : d.mean (fun x => if f x ∈ carrier V then 1 else 0) = (Z.card:ℝ)/n := by
    unfold d Z
    rw [FiniteLaw.mean_uniformOn, ← sum_filter, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, div_eq_mul_inv, mul_comm]
  rw [hz] at hs
  have hdiv : defect U S / (c*n) ≤ (Z.card:ℝ)/n := by
    apply (div_le_div_iff₀ hcn hn).mpr
    exact (mul_le_mul_of_nonneg_right hsize hn.le).trans_eq (by ring)
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hdiv).trans hs)

omit [NeZero n] in
private theorem sample_insert {M : ℕ} (x : Fin n) (v : Fin M → Fin n)
    (f : Fin n → Fin n) :
    univ.image (f ∘ (Fin.cons x v : Fin (M+1) → Fin n)) =
      insert (f x) (univ.image (f ∘ v)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · apply mem_insert_of_mem
      exact mem_image.mpr ⟨j,mem_univ _,by simp⟩
  · intro hy
    rcases mem_insert.mp hy with h|h
    · exact mem_image.mpr ⟨0,mem_univ _,by simp [h]⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i.succ,mem_univ _,by simp⟩

private theorem defect_mean (U : Submodule ℚ (Fin n → ℚ)) (c : ℝ)
    (f : Fin n → Fin n) (M : ℕ) (hc : 1 ≤ c*n)
    (hf : carrier U ⊆ univ.image f)
    (hd : ∀ S : Finset (Fin n), (finrank ℚ (spaceOn U S) : ℝ) ≤ c*S.card) :
    ((FiniteLaw.uniformOn univ univ_nonempty).powers M).mean
       (fun v => defect U (univ.image (f ∘ v))) ≤ (n:ℝ)*(1-1/(c*n))^M := by
  let d : FiniteLaw (Fin n) := FiniteLaw.uniformOn univ univ_nonempty
  induction M with
  | zero =>
    rw [pow_zero, mul_one]
    apply FiniteLaw.mean_le
    intro v
    unfold defect
    apply Nat.cast_le.mpr
    exact (Submodule.finrank_le _).trans_eq (by rw [finrank_pi,Fintype.card_fin])
  | succ M ih =>
    rw [FiniteLaw.mean_cons, d.mean_comm (d.powers M)
      (fun x v => defect U (univ.image (f ∘ (Fin.cons x v : Fin (M+1) → Fin n))))]
    simp only [sample_insert]
    have hcoef : 0 ≤ 1-1/(c*n) := sub_nonneg.mpr
      ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one hc)).mpr (by simpa only [one_mul] using hc))
    rw [pow_succ, ←mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih hcoef)
    rw [← FiniteLaw.mean_mul]
    exact FiniteLaw.mean_mono _ fun v => defect_one U c f _ hc hf hd

theorem sampled (U : Submodule ℚ (Fin n → ℚ)) (c : ℝ)
    (f : Fin n → Fin n) (M : ℕ) (hc : 1 ≤ c*n)
    (hf : carrier U ⊆ univ.image f)
    (hd : ∀ S : Finset (Fin n), (finrank ℚ (spaceOn U S) : ℝ) ≤ c*S.card) :
    ((FiniteLaw.uniformOn univ univ_nonempty).powers M).prob
      (fun v => projRank U (univ.image (f ∘ v)) < finrank ℚ U) ≤
        (n:ℝ)*(1-1/(c*n))^M := by
  refine le_trans ?_ (defect_mean U c f M hc hf hd)
  unfold FiniteLaw.prob
  apply FiniteLaw.mean_mono
  intro v
  let S := univ.image (f ∘ v)
  change flag (projRank U S < finrank ℚ U) ≤ defect U S
  by_cases h : projRank U S < finrank ℚ U
  · rw [flag_of_true h]
    have he := projRank_add U S
    unfold defect
    exact_mod_cast (show 1 ≤ finrank ℚ (spaceOn U Sᶜ) by omega)
  rw [flag_of_false h]
  exact Nat.cast_nonneg _

end Cerny.Model
