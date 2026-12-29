module

public import Cerny.RecordsCounts

/-!
# Part 1.5. Finite rank product

We prove the rank product inequality using a single selected comparison
word. All budgets are natural numbers. The sole probabilistic hypothesis
for the product is common-word comparison with coefficient one half.
-/

@[expose] public section

namespace DFA

/-- Arithmetic in the rank product. The case split is needed when the
missing part has a large fraction of the comparison rank. -/
theorem rank_product_numeric {x z r l u e k t : ℕ}
    (hz : 0 < z) (hr : r ≤ z) (huz : u ≤ z)
    (hl : l ≤ x) (hk : k + u ≤ x)
    (he : e + r ≤ x) (ht : t + r ≤ z + k)
    {c : ℕ} (hc : l + r ≤ u + z + c)
    (hprod : (z : ℝ) * c ≤ 2 * (e : ℝ) * t) :
    (l : ℝ) - z ≤ (z : ℝ) - r + 2 / (z : ℝ) * ((x : ℝ) - r) ^ 2 := by
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  have hr' : (r : ℝ) ≤ z := by exact_mod_cast hr
  have huz' : (u : ℝ) ≤ z := by exact_mod_cast huz
  have hl' : (l : ℝ) ≤ x := by exact_mod_cast hl
  have he' : (e : ℝ) ≤ (x : ℝ) - r := le_sub_iff_add_le.mpr (by exact_mod_cast he)
  have hx : 0 ≤ (x : ℝ) - r := (Nat.cast_nonneg _).trans he'
  have ht' : (t : ℝ) ≤ ((x : ℝ) - r) + ((z : ℝ) - u) := by
    have hnat : t + r + u ≤ x + z := by omega
    have hreal : (t : ℝ) + r + u ≤ (x : ℝ) + z := by exact_mod_cast hnat
    linarith only [hreal]
  have hc' : (l : ℝ) + r ≤ (u : ℝ) + z + c := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ hz'
  rw [mul_add, ← mul_assoc (z : ℝ) (2 / z), mul_div_cancel₀ _ hz'.ne']
  by_cases hbig : (z : ℝ) ≤ 2 * ((x : ℝ) - r)
  · have ha : (l : ℝ) - z ≤ (x : ℝ) - r := by linarith only [hl', hr']
    have hb := mul_le_mul_of_nonneg_left ha hz'.le
    have hd := mul_le_mul_of_nonneg_right hbig hx
    linarith only [hb, hd, mul_nonneg hz'.le (sub_nonneg.mpr hr')]
  · have hp : (z : ℝ) * c ≤
        2 * ((x : ℝ) - r) * (((x : ℝ) - r) + ((z : ℝ) - u)) := by
      apply hprod.trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left he' (by norm_num)) ht'
        (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hx)
    have hq := mul_le_mul_of_nonneg_right (le_of_not_ge hbig) (sub_nonneg.mpr huz')
    linarith only [hp, hq, mul_le_mul_of_nonneg_left hc' hz'.le]

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ] (A : DFA α σ)

theorem WordComparison.rank_product {A : DFA α σ}
    {L₀ : ℕ} (hcomp : A.WordComparison L₀ (1 / 2)) (a h : ℕ) :
    let L := 2 * a + L₀
    let h' := 2 * h + L
    (A.minRank L : ℝ) - A.minRank h ≤
      (A.minRank h : ℝ) - A.minRank h' +
        2 / (A.minRank h : ℝ) * ((A.minRank a : ℝ) - A.minRank h') ^ 2 := by
  intro L h'
  obtain ⟨b, hb, hbx⟩ := A.exists_minRank a
  obtain ⟨w, hw, hwz⟩ := A.exists_minRank h
  let X := A.fullImage b
  let Z := A.fullImage w
  let E := X \ A.act Z b
  have hzx : A.act Z b ⊆ X := A.act_subset_fullImage _ _
  have hxc : X.card = A.minRank a := hbx
  have hzc : Z.card = A.minRank h := hwz
  obtain ⟨D, hD, hsplit, hk⟩ := A.exists_collision_subset X w
  obtain ⟨v, hv, hprod⟩ := hcomp.select_hits Z E D (A.fullImage_nonempty w) b
  have hbound (t : List α) (ht : t.length ≤ L) :
      (A.hits Z t D).card + A.minRank h' ≤ Z.card + (A.act D w).card := by
    have hlen : (w ++ (t ++ w)).length ≤ h' := by
      simp only [List.length_append]
      unfold h'
      omega
    have hm : A.minRank h' ≤ (A.act Z (t ++ w)).card := by
      rw [show A.act Z (t ++ w) = A.fullImage (w ++ (t ++ w)) from
        (A.fullImage_append _ _).symm]
      exact A.minRank_le hlen
    exact (Nat.add_le_add le_rfl hm).trans (A.card_hits_add_card_act_le _ _ _ _)
  have hshort : (v ++ b).length ≤ L := by rw [List.length_append]; unfold L; omega
  have hfull : (b ++ (v ++ b)).length ≤ L := by
    simp only [List.length_append]
    unfold L
    omega
  have hret : A.act X (v ++ b) ⊆ X := by
    rw [act_append]
    exact A.act_subset_fullImage _ _
  have hcover : X ⊆ A.act Z b ∪ E := by
    rw [Finset.union_comm, Finset.sdiff_union_of_subset hzx]
  have hh := A.card_two_sources_le X Z E D b (v ++ b) hcover hret
  have hstart : A.minRank L ≤ (A.act X (v ++ b)).card := by
    rw [show A.act X (v ++ b) = A.fullImage (b ++ (v ++ b)) from
      (A.fullImage_append _ _).symm]
    exact A.minRank_le hfull
  have hocc : A.minRank h' ≤ (A.act Z b).card := by
    rw [show A.act Z b = A.fullImage (w ++ b) from (A.fullImage_append _ _).symm]
    apply A.minRank_le
    rw [List.length_append]
    unfold h' L
    omega
  have hrest : E.card + (A.act Z b).card = X.card := Finset.card_sdiff_add_card_eq_card hzx
  have hsum := Finset.card_sdiff_add_card_eq_card hD
  have hfinal := hbound _ hfull
  have hle : A.minRank L ≤ X.card := hstart.trans (A.card_act_le _ _)
  have hr : A.minRank h' ≤ Z.card := by
    rw [hzc]
    exact A.minRank_antitone (by unfold h'; omega)
  have hsmall : (A.act X w).card ≤ Z.card :=
    Finset.card_le_card (A.act_subset_fullImage _ _)
  rw [← hxc, ← hzc]
  exact rank_product_numeric (A.rank_pos w) hr hsmall hle (by omega)
    (by omega) (hbound _ hshort) (by omega) hprod

end DFA
