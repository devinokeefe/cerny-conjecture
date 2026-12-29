module

public import Cerny.RecordsStopBlend

/-!
# Subquadratic mixing. A branch with positive conditional success

Choose the fan target after fixing the law of the future word.
No fan construction is required to protect the whole first chart.
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

def PairChoice (A : DFA ι (Fin n)) (b : List ι) (H L : ℕ) : Prop :=
  ∀ U : Draw ι, Through U H → ∀ x y : Fin n, x ≠ y →
    ∃ v : List ι, v.length ≤ L ∧
      1/4 ≤ U.mean (fun u => seen A b x y (v ++ u))

theorem good_points {D : ℝ} (hs : ∀ i, (R.card : ℝ) -
    (A.act R (U.word i ++ b)).card ≤ D) :
    ∃ T ⊆ R, (R.card : ℝ) - T.card ≤ 8*D ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 3/4 ≤ U.mean (seen A b x y) := by
  classical
  choose I hi hu using fun i =>
    remove_bad_origins R ∅ (fun x => A.evalFrom x (U.word i ++ b))
  let q := fun x => U.law.prob (fun i => x ∈ I i)
  have hq : (∑ x ∈ R, q x) ≤ 2*D := by
    unfold q FiniteLaw.prob
    rw [← U.law.mean_sum]
    apply U.law.mean_le
    intro i
    have he := A.sum_flag_hits R (I i) []
    simp only [DFA.evalFrom_nil] at he
    rw [he]
    have hd : (A.hits R [] (I i)).card ≤ (I i).card := Finset.card_le_card
      fun _ hx => by simpa using (A.mem_hits.mp hx).2
    have hK : (I i).card ≤ 2 * (R.card - (A.act R (U.word i ++ b)).card) := by
      simpa only [Finset.card_empty, add_zero, DFA.act] using hi i
    have hK' := (Nat.cast_le.mpr (hd.trans hK) : ((A.hits R [] (I i)).card:ℝ) ≤ _)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (A.card_act_le _ _)] at hK'
    linarith only [hK',hs i]
  let T := R.filter fun x => q x ≤ 1/4
  have ht := (Finset.filter_subset (fun x => q x ≤ 1/4) R)
  refine ⟨T,ht,?_,?_⟩
  · have hl : ((R \ T).card:ℝ)*(1/4) ≤ ∑ x ∈ R, q x := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (show R \ T ⊆ R from Finset.sdiff_subset)
        (fun _ _ _ => U.law.prob_nonneg _))
      apply Finset.sum_le_sum
      intro x hx
      exact (lt_of_not_ge fun h => (Finset.mem_sdiff.mp hx).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,h⟩)).le
    rw [Finset.card_sdiff_of_subset ht,Nat.cast_sub (Finset.card_le_card ht)] at hl
    linarith only [hl,hq]
  intro x hx y hy hxy
  have hh : 1 ≤ q x + U.mean (seen A b x y) := by
    unfold q FiniteLaw.prob Draw.mean
    rw [← FiniteLaw.mean_add]
    apply U.law.le_mean
    intro i
    by_cases hh : x ∈ I i
    · rw [flag_of_true hh]
      exact le_add_of_nonneg_right (flag_nonneg _)
    have hd : A.evalFrom x (U.word i ++ b) ≠ A.evalFrom y (U.word i ++ b) :=
      fun he => hxy (((hu i x (ht hx) hh).1 y (ht hy) he.symm).symm)
    unfold seen apart
    rw [flag_of_true hd]
    exact le_add_of_nonneg_left (flag_nonneg _)
  have hx' : q x ≤ 1/4 := (Finset.mem_filter.mp hx).2
  linarith only [hh,hx']

theorem pair_choice {D α : ℝ} (hR : α*n + 8*D ≤ R.card)
    (hl : ∀ v : List ι, v.length ≤ H →
      (R.card : ℝ) - (A.act R (v ++ b)).card ≤ D)
    (hf : ∀ T ⊆ R, α*n ≤ T.card → ∀ x y : Fin n, x ≠ y →
      ∃ s : ℕ, 2 ≤ s ∧ A.FanAt x y T s L) :
    PairChoice A b H L := by
  intro U hU x y hxy
  obtain ⟨T,hT,hc,ht⟩ := good_points (U := U) (fun i => hl (U.word i) (hU i))
  obtain ⟨s,hs,z,w,len,hx,hy,hi⟩ :=
    hf T hT (by linarith only [hc,hR]) x y hxy
  let i : Fin s := ⟨0,by omega⟩
  let j : Fin s := ⟨1,by omega⟩
  have hne : A.evalFrom y (w i) ≠ A.evalFrom y (w j) :=
    fun he => (show i ≠ j from fun h => by have hf := congrArg Fin.val h; change 0 = 1 at hf; omega) (hi he)
  have h := ht _ (hy i) _ (hy j) hne
  have hd : 3/4 ≤ U.mean (fun u => seen A b x y (w i ++ u)) +
      U.mean (fun u => seen A b x y (w j ++ u)) := by
    rw [← Draw.mean_add]
    apply h.trans
    apply U.mean_mono
    intro u
    rw [seen_append, seen_append, hx, hx]
    unfold seen apart
    by_cases he : A.evalFrom z (u ++ b) = A.evalFrom (A.evalFrom y (w i)) (u ++ b)
    · rw [he]
      exact le_add_of_nonneg_left (flag_nonneg _)
    rw [flag_of_true he]
    exact (flag_le_one _).trans (le_add_of_nonneg_right (flag_nonneg _))
  by_cases hh : 1/4 ≤ U.mean (fun u => seen A b x y (w i ++ u))
  · exact ⟨w i,len i,hh⟩
  exact ⟨w j,len j,by linarith only [hd,hh]⟩

end Cerny.Short
