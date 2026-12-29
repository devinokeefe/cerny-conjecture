module

public import Cerny.RecordsModelFrame
public import Cerny.RecordsStopLive

/-! # A bounded physical tuple for the interpolation argument -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module
open scoped Classical

universe u

variable {n d H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {a D : List ι} {L R : Draw ι} {C α ε : ℝ}
    {W : Submodule ℚ (Fin n → ℚ)}

private theorem tuple_missing (f : Frame A Y a W L R H d C α ε) (i : L.Ω) :
    (A.act Y D \ A.act (A.act Y (L.word i ++ a)) D).card ≤ d := by
  obtain ⟨j⟩ := R.law.exists_sample
  have ht := f.room i j
  have hl := f.loss (L.word i ++ a) (by rw [List.length_append]; omega)
  let S := A.act Y (L.word i ++ a)
  have hs : S ⊆ Y := by
    dsimp [S]
    rw [A.act_append]
    exact (A.act_subset_fullImage _ _).trans f.image
  have hu : A.act Y D \ A.act S D ⊆ A.act (Y \ S) D := by
    intro y hy
    obtain ⟨h, hn⟩ := mem_sdiff.mp hy
    obtain ⟨x, hx, he⟩ := A.mem_act.mp h
    exact A.mem_act.mpr ⟨x, mem_sdiff.mpr ⟨hx, fun h' => hn (A.mem_act.mpr ⟨x, h', he⟩)⟩, he⟩
  apply ((card_le_card hu).trans (A.card_act_le _ _)).trans
  rwa [card_sdiff_of_subset hs]

private theorem tuple_select_label (f : Frame A Y a W L R H d C α ε)
    (hd : α*n ≤ (A.act Y D).card) (hs : 8*(d:ℝ) ≤ α*n) (hk : 8 ≤ α*K) :
    ∃ y, (A.wordFibre (a ++ D) y).card ≤ K ∧
      1/2 ≤ L.law.prob (fun i => y ∈ A.act (A.act Y (L.word i ++ a)) D) := by
  let T := A.act Y D
  let V (i : L.Ω) := A.act (A.act Y (L.word i ++ a)) D
  let p (y : Fin n) := L.law.prob (fun i => y ∉ V i)
  let w (y : Fin n) := ((A.wordFibre (a ++ D) y).card : ℝ)
  have hα := f.positive
  have hn : 0 < n := by simpa using A.card_pos
  have hn' : 0 < (n:ℝ) := by positivity
  have hK : 0 < (K:ℝ) := by
    by_contra! h
    linarith only [hk,mul_nonpos_of_nonneg_of_nonpos hα.le h]
  have ht : 0 < (T.card:ℝ) := lt_of_lt_of_le (mul_pos hα hn') hd
  have hp : ∑ y ∈ T, p y ≤ d := by
    unfold p FiniteLaw.prob
    rw [← FiniteLaw.mean_sum]
    apply L.law.mean_le
    intro i
    have he : T.filter (fun y => y ∉ V i) = T \ V i := by ext; simp
    have hf : (∑ y ∈ T, flag (y ∉ V i)) = ((T.filter (fun y => y ∉ V i)).card : ℝ) := by
      rw [← sum_boole (R := ℝ) (fun y => y ∉ V i) T]
      apply sum_congr rfl
      intro y _
      by_cases h : y ∈ V i <;> simp [h]
    rw [hf,he]
    exact_mod_cast tuple_missing (D:=D) f i
  have hw : ∑ y ∈ T, w y ≤ n := by
    apply le_trans _ (wordFibre_total A (a ++ D)).le
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hcost : ∑ y ∈ T, (p y + w y/(K:ℝ)) ≤ (T.card:ℝ)/4 := by
    rw [sum_add_distrib, ← sum_div]
    have haux : (n:ℝ)/K ≤ α*n/8 := by
      rw [div_le_iff₀ hK]
      linarith only [mul_le_mul_of_nonneg_right hk hn'.le]
    change α*n ≤ (T.card:ℝ) at hd
    linarith only [hd,hs,hp,(div_le_div_of_nonneg_right hw hK.le).trans haux]
  obtain ⟨y,_,hy⟩ := T.exists_min_image (fun z => p z + w z/(K:ℝ))
      (card_pos.mp (Nat.cast_pos.mp ht))
  have hc := (sum_le_sum hy).trans hcost
  rw [sum_const,nsmul_eq_mul] at hc
  have hc' : p y + w y/(K:ℝ) ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hc]
  have hp' : 0 ≤ p y := L.law.prob_nonneg _
  have hw' : 0 ≤ w y/(K:ℝ) := div_nonneg (Nat.cast_nonneg _) hK.le
  refine ⟨y, ?_, ?_⟩
  · have le : w y / (K:ℝ) ≤ 1 := by linarith only [hc',hp']
    exact Nat.cast_le.mp ((div_le_one hK).mp le)
  · have he : p y = 1 - L.law.prob (fun i => y ∈ V i) := L.law.prob_not _
    change 1/2 ≤ L.law.prob (fun i => y ∈ V i)
    linarith only [he,hc',hw']

/-- The fibre of the composed readout is fixed before drawing L.
Its intersection with the reached labels has zero sum on every
row of the selector kernel, even when several origins coalesce. -/
private theorem tuple_good (hw : W ≤ Four.null ℚ A Y D) (v : List ι) (y : Fin n) :
    Good A Y W v (A.wordFibre (a ++ D) y ∩ A.act Y v) := by
  refine ⟨inter_subset_right, fun b hb => ?_⟩
  obtain ⟨hzero, hs⟩ := mem_null.mp (hw hb)
  have ht : supp (push ℚ A v b) ⊆ A.act Y v := supp_push hs _
  calc
    _ = ∑ z ∈ A.wordFibre (a ++ D) y, push ℚ A v b z := by
      apply sum_subset inter_subset_left
      intro z hz h
      exact supp_sub.mp ht z (fun h' => h (mem_inter.mpr ⟨hz,h'⟩))
    _ = push ℚ A (a ++ D) (push ℚ A v b) y := by
      rw [DFA.wordFibre, sum_filter, push_apply]
    _ = 0 := by
      rw [← push_append, ← List.append_assoc, hzero]
      rfl

theorem tuple_selection (f : Frame A Y a W L R H d C α ε)
    (hw : W ≤ Four.null ℚ A Y D)
    (hd : α*n ≤ (A.act Y D).card) (hs : 8*(d:ℝ) ≤ α*n) (hk : 8 ≤ α*K) :
    ∃ Z, Lift A Y W L Z K (1/(2*2^K)) := by
  obtain ⟨y,hy,hprob⟩ := tuple_select_label f hd hs hk
  let F := A.wordFibre (a ++ D) y
  let P (Z : Finset (Fin n)) (i : L.Ω) :=
    0 < Z.card ∧ Good A Y W (L.word i) Z
  have hlower : 1/2 ≤ ∑ Z ∈ F.powerset, L.law.prob (P Z) := by
    apply le_trans hprob
    apply le_trans _ (L.law.prob_exists_le_sum F.powerset P)
    apply L.law.prob_mono
    intro i hi
    rw [A.act_append] at hi
    obtain ⟨x,hx,he⟩ := A.mem_act.mp hi
    obtain ⟨z,hz,hzx⟩ := A.mem_act.mp hx
    have hzF : z ∈ F := A.mem_wordFibre.mpr (by rw [DFA.evalFrom_of_append,hzx,he])
    exact ⟨F ∩ A.act Y (L.word i), mem_powerset.mpr inter_subset_left,
      card_pos.mpr ⟨z,mem_inter.mpr ⟨hzF,hz⟩⟩, tuple_good hw _ _⟩
  obtain ⟨Z,hZ,hmax⟩ := F.powerset.exists_max_image (fun X => L.law.prob (P X))
    ⟨F,mem_powerset.mpr Subset.rfl⟩
  have hsize : Z.card ≤ K := (card_le_card (mem_powerset.mp hZ)).trans hy
  have hmass : 1/(2*2^K) ≤ L.law.prob (P Z) := by
    have h := hlower.trans (sum_le_sum hmax)
    rw [sum_const,nsmul_eq_mul,card_powerset] at h
    have hf : ((2^F.card : ℕ):ℝ) ≤ (2:ℝ)^K := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hy
    have hu := h.trans (mul_le_mul_of_nonneg_right hf (L.law.prob_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu]
  have hz : 0 < Z.card := by
    by_contra hn
    have hne : ¬ Z.Nonempty := fun h => hn (card_pos.mpr h)
    have hzero : L.law.prob (P Z) = 0 := by simp [P,FiniteLaw.prob,hne]
    rw [hzero] at hmass
    exact (not_lt_of_ge hmass) (by positivity)
  exact ⟨Z,hz,hsize,hmass.trans (L.law.prob_mono fun _ hi => hi.2)⟩

end Cerny.Model

