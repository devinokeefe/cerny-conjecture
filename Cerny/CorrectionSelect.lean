module

public import Cerny.CorrectionMarks
public import Cerny.CorrectionEnd

/-!
# Case B, §§8.1 and 8.3. Selecting one realization

The selection inequality has the form
M · k · a < (1 − M · (δ + j · a)) · τ.
Here j and k count exceptional positions in the two tests, a bounds each atom
of the first return and τ is the allowed failure probability on the next
independent draw. Selection is completed before ranging over short words.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ α Ω Λ : Type*} [Fintype Ω] [Fintype Λ]

/-- Finite error budget for selection, with no asymptotic convention. -/
def SelectionGap (M j k : ℕ) (a δ τ : ℝ) : Prop :=
  M * (k * a) < (1 - M * (δ + j * a)) * τ

theorem SelectionGap.mono {a δ τ : ℝ} {M M' j j' k k' : ℕ}
    (h : SelectionGap M j k a δ τ) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hm : M' ≤ M) (hj : j' ≤ j) (hk : k' ≤ k) :
    SelectionGap M' j' k' a δ τ := by
  have hM : (M' : ℝ) ≤ M := Nat.cast_le.mpr hm
  have hJ : j' * a ≤ j * a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) ha
  have hK : k' * a ≤ k * a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) ha
  have h₁ := mul_le_mul hM hK (mul_nonneg (Nat.cast_nonneg _) ha) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul hM (add_le_add le_rfl hJ)
    (add_nonneg hδ (mul_nonneg (Nat.cast_nonneg _) ha)) (Nat.cast_nonneg _)
  exact (h₁.trans_lt h).trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left h₂ _) hτ)

variable [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {X Y : Finset σ} {valid : (σ → ℝ) → Prop} {M D : ℕ}
    {err : (σ → ℝ) → σ → ℝ} {V : Submodule ℝ (σ → ℝ)}
    {p : FiniteLaw Ω} {C : Ω → List α}
    {a δ τ : ℝ} {I : Ω → Finset σ} {Z₀ : Finset σ}

/-- B8.3.18. One draw simultaneously preserves all old marks, avoids the
exceptional intermediate origins and permits the subsequent reading. -/
theorem choose_preserving_return
    (hcode : IntegralCode X valid M err V) (hp : PreparedReturn A X Y valid err p C δ I)
    (hpC : AtomBound p (fun i x => A.evalFrom x (C i)) a)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (q : FiniteLaw Λ) (B : Λ → List α) (v : List α)
    (hx : ∀ j, A.act X (v ++ B j) ⊆ X)
    (hl : ∀ j, X.card - (A.act X (v ++ B j)).card ≤ D)
    (hv : X.card - (A.act X v).card ≤ D)
    (hgap : SelectionGap M ((X \ Y).card + (2 * D + (A.act X v \ Z₀).card))
      (transportCost D (finrank ℝ V) M + (X \ Y).card) a δ τ)
    (S : σ → ℝ) (hs : valid S) :
    ∃ (i : Ω) (K : Λ → Finset σ),
      (∀ j, TransferAway A X Y valid err (v ++ B j) (K j)) ∧
      (∀ x ∈ rowSupport (restrictRow Y (err S)),
        x ∉ I i ∧ A.evalFrom x (C i) ∈ Y ∧
        UniqueOrigin X (fun y => A.evalFrom y v) (A.evalFrom x (C i)) ∧
        A.evalFrom (A.evalFrom x (C i)) v ∈ Z₀) ∧
      q.prob (BadSecond (rowSupport (restrictRow Y (err S))) K
        (fun i x => A.evalFrom x (C i)) i) < τ := by
  let P := rowSupport (restrictRow Y (err S))
  have hPX : P ⊆ X := (hcode.restrict Y).support _ hs
  have hPY : P ⊆ Y := fun _ hx => restrictRow_mem (mem_rowSupport.mp hx)
  have hP : P.card ≤ M := by
    have hr := hcode.restrict Y
    exact_mod_cast ((hr.integral _ hs).card_support.trans (hr.mass _ hs))
  choose K hK hK' using fun j => hcode.transferAway Y (hx j) (hl j)
  obtain ⟨J, hJ, hJ'⟩ := remove_bad_origins X (A.act X v \ Z₀) (fun x => A.evalFrom x v)
  change J.card ≤ 2 * (X.card - (A.act X v).card) + _ at hJ
  have hj : ((X \ Y) ∪ J).card ≤ (X \ Y).card + (2 * D + (A.act X v \ Z₀).card) :=
    (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨i, hi, hi'⟩ := choose_safe_draw hpC ha P I ((X \ Y) ∪ J)
    (fun x hx => hp.good x (hPY hx)) q K hK hτ (hgap.mono ha hδ hτ hP hj le_rfl)
  refine ⟨i, K, hK', ?_, hi'⟩
  intro x hxP
  obtain ⟨hnot, hmiss⟩ := hi x hxP
  have hinto := (hp.transfer i x (hPX hxP) hnot).2.1
  obtain ⟨hu, hgood⟩ :=
    hJ' _ hinto (fun hmem => hmiss (Finset.mem_union_right _ hmem))
  have hxy : A.evalFrom x (C i) ∈ Y := Classical.byContradiction fun hn =>
    hmiss (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hinto, hn⟩))
  refine ⟨hnot, hxy, hu, ?_⟩
  exact Classical.byContradiction fun hn =>
    hgood (Finset.mem_sdiff.mpr ⟨A.mem_act.mpr ⟨_, hinto, rfl⟩, hn⟩)

/-- The common initial pair of rows required by B8.3.15. -/
structure FixedCorrection (A : DFA α σ) (Y Z₀ : Finset σ)
    (valid : (σ → ℝ) → Prop) (err : (σ → ℝ) → σ → ℝ)
    (q : FiniteLaw Λ) (B : Λ → List α) (M : ℕ) (τ : ℝ)
    (b e : σ → ℝ) : Prop where
  integral : IntegralRow e
  mass : massAbs e ≤ (M : ℝ)
  support : rowSupport e ⊆ Z₀
  images : ∀ u : List α, u.length < Fintype.card σ → ∀ j,
    valid (A.pushRow (u ++ B j) b) ∧
    score (restrictRow Y (err (A.pushRow (u ++ B j) b))) ≤ score e
  base : ∀ x, e x ≠ 0 →
    |(q.mean fun j => restrictRow Y (err (A.pushRow (B j) b))
      (A.evalFrom x (B j))) - e x| ≤ (2 * (M : ℝ)) * τ

/-- B8.3.19. A probabilistic exact reading gives an absolute expected error,
with the exceptional event cost stated at the full integer mass bound. -/
theorem base_reading_of_success (q : FiniteLaw Λ) (f : Λ → ℝ) (b : ℝ)
    (bad : Λ → Prop) (hbad : q.prob bad ≤ τ) (hb : |b| ≤ (M : ℝ))
    (hf : ∀ j, |f j| ≤ (M : ℝ)) (heq : ∀ j, ¬bad j → f j = b) :
    |q.mean f - b| ≤ (2 * (M : ℝ)) * τ := by
  have hbound (j : Λ) (_ : bad j) : |f j - b| ≤ 2 * (M : ℝ) := by
    have h := abs_sub_le (f j) 0 b
    simp only [sub_zero, zero_sub, abs_neg] at h
    linarith [hf j]
  have h := q.abs_mean_sub_le_of_good (f := f) (g := fun _ => b)
    (P := bad) (a := 0) le_rfl (fun j hj => by rw [heq j hj]; simp) hbound
  rw [q.mean_const, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left hbad
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))

/-- B8.3.20. Extract one correction before any short command is chosen. -/
theorem exists_fixed_correction
    (hcode : IntegralCode X valid M err V) (hp : PreparedReturn A X Y valid err p C δ I)
    (hpC : AtomBound p (fun i x => A.evalFrom x (C i)) a)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (q : FiniteLaw Λ) (B : Λ → List α) (v : List α)
    (hx : ∀ j, A.act X (v ++ B j) ⊆ X)
    (hl : ∀ j, X.card - (A.act X (v ++ B j)).card ≤ D)
    (hv : X.card - (A.act X v).card ≤ D)
    (hgap : SelectionGap M ((X \ Y).card + (2 * D + (A.act X v \ Z₀).card))
      (transportCost D (finrank ℝ V) M + (X \ Y).card) a δ τ)
    (S : σ → ℝ) (hs : valid S)
    (hfirst : ∀ i, valid (A.pushRow (C i) S) ∧
      score (restrictRow Y (err (A.pushRow (C i) S))) ≤ score (restrictRow Y (err S)))
    (hall : ∀ i (u : List α), u.length < Fintype.card σ → ∀ j,
      valid (A.pushRow (u ++ B j) (A.pushRow v (A.pushRow (C i) S))) ∧
      score (restrictRow Y (err (A.pushRow (u ++ B j) (A.pushRow v (A.pushRow (C i) S))))) ≤
        score (restrictRow Y (err S))) :
    ∃ i e, FixedCorrection A Y Z₀ valid err q B M τ
      (A.pushRow v (A.pushRow (C i) S)) e := by
  obtain ⟨i, K, hK, hi, hbad⟩ := choose_preserving_return hcode hp hpC
    ha hδ hτ q B v hx hl hv hgap S hs
  let c := fun W => restrictRow Y (err W)
  let S₁ := A.pushRow (C i) S
  let e := A.pushRow v (c S₁)
  have hs₁ : valid S₁ := (hfirst i).1
  obtain ⟨heq, hscore⟩ := first_draw_equal hcode S hs hs₁ Y (hp.transfer i)
    (fun x hx => ⟨(hi x hx).1, (hi x hx).2.1⟩) (hfirst i).2
  have hr := hcode.restrict Y
  have hmarks : ∀ y ∈ rowSupport (c S₁),
      ∃ x ∈ rowSupport (c S), A.evalFrom x (C i) = y := by
    intro y hy
    change y ∈ rowSupport (restrictRow Y (err (A.pushRow (C i) S))) at hy
    rw [heq] at hy
    exact A.mem_act.mp (pushRow_support (A := A) (C i) (Finset.Subset.refl _) hy)
  have huniq : ∀ y ∈ rowSupport (c S₁),
      UniqueOrigin X (fun y => A.evalFrom y v) y ∧ A.evalFrom y v ∈ Z₀ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hmarks y hy
    exact (hi x hx).2.2
  have hm : massAbs e ≤ (M : ℝ) := (massAbs_push_le A v _).trans (hr.mass S₁ hs₁)
  have hes : score e = score (c S) :=
    (score_push_of_unique A v (hr.support S₁ hs₁) (fun y hy => (huniq y hy).1)).trans hscore
  refine ⟨i, e, IntegralRow.push A v (hr.integral S₁ hs₁), hm, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := A.mem_act.mp
      (pushRow_support (A := A) v (Finset.Subset.refl _) hz)
    exact (huniq y hy).2
  · intro u hu j
    exact ⟨(hall i u hu j).1, (hall i u hu j).2.trans_eq hes.symm⟩
  · intro z hz
    have hvalid (j : Λ) : valid (A.pushRow (B j) (A.pushRow v S₁)) :=
      (hall i [] A.card_pos j).1
    refine base_reading_of_success q _ _ _ hbad.le ((abs_le_massAbs e z).trans hm)
      (fun j => (abs_le_massAbs _ _).trans (hr.mass _ (hvalid j))) ?_
    intro j hj
    have hu (y : σ) (hy : y ∈ rowSupport (c S₁)) :
        UniqueOrigin X (fun y => A.evalFrom y v) y ∧ y ∉ K j := by
      obtain ⟨x, hx, rfl⟩ := hmarks y hy
      exact ⟨(hi x hx).2.2.1, fun hk => hj ⟨x, hx, hk⟩⟩
    have he := second_draw_equal hcode S₁ hs₁ v (B j)
      (by rw [DFA.pushRow_append]; exact hvalid j) (hK j) hu hz
    rw [DFA.pushRow_append] at he
    exact he

end Cerny
