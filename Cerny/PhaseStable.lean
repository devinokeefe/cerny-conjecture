module

public import Cerny.PhaseEntropy
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

/-!
# B.4. Uniform subfamily with stable conditional statistics

Optimize over the nonempty subsets of the proposed family. Both parts
of a partition are competitors. The size hypothesis K log M > n log n
ensures at least two maps in the chosen family.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Sampling

open Finset Real

variable {Q : Type*} [Fintype Q]

/-- B.4.16. Jensen gain for a single output in count units. -/
theorem entropy_split {F C D : Finset (Q → Q)}
    (hc : C.Nonempty) (hd : D.Nonempty)
    (hcard : (C.card : ℝ) + D.card = F.card)
    (hcount : ∀ i y, count C i y + count D i y = count F i y)
    (i : Q) :
    ∑ y, hell (count C i y) ((C.card : ℝ) / F.card * count F i y) ≤
      entropy F i - entropy C i - entropy D i := by
  have hc' : 0 < (C.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hc)
  have hd' : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hd)
  have hf' : 0 < (F.card : ℝ) := by linarith
  have hp : (C.card : ℝ) / F.card + D.card / F.card = 1 := by
    rw [← add_div, hcard, div_self hf'.ne']
  have h (y : Q) := split_hell (count_nonneg C i y) (count_nonneg D i y)
    (div_pos hc' hf') (div_pos hd' hf') hp
  have hs := sum_le_sum (s := univ) fun y _ => h y
  simp only [hcount, sum_sub_distrib, sum_add_distrib, ← sum_mul, count_sum,
    log_div hc'.ne' hf'.ne', log_div hd'.ne' hf'.ne'] at hs
  unfold entropy
  unfold massLog at *
  linarith [congrArg (fun x => x * log F.card) hcard]

lemma split_cost {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : a + b = m) :
    massLog m - massLog a - massLog b ≤ a * (1 + log (m / a)) := by
  have hm' : 0 < m := by linarith
  have h := log_le_sub_one_of_pos (div_pos hm' hb)
  rw [log_div hm'.ne' hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hb.ne'] at h'
  rw [log_div hm'.ne' ha.ne']
  unfold massLog
  linarith [congrArg (fun x => x * log m) hm]

def potential (K : ℝ) (F : Finset (Q → Q)) : ℝ :=
  K * massLog F.card - ∑ i, entropy F i

def score (K : ℝ) (F : Finset (Q → Q)) : ℝ := potential K F / F.card

def Stable (K : ℝ) (F : Finset (Q → Q)) : Prop :=
  ∀ C ⊆ F, C.Nonempty → score K C ≤ score K F

lemma score_pos [Nonempty Q] {K : ℝ} {F : Finset (Q → Q)} (hF : F.Nonempty)
    (h : Fintype.card Q * log (Fintype.card Q) < K * log F.card) :
    0 < score K F := by
  have hm : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hF)
  have he := sum_le_sum (s := univ) fun i _ => entropy_le hF i
  rw [sum_const, card_univ, nsmul_eq_mul] at he
  unfold score potential massLog
  exact div_pos (by linarith [mul_lt_mul_of_pos_left h hm]) hm

lemma card_ge_two {K : ℝ} {F : Finset (Q → Q)} (hF : F.Nonempty)
    (h : 0 < score K F) : 2 ≤ F.card := by
  by_contra! hc
  have h₁ : F.card = 1 := by have := card_pos.mpr hF; omega
  have he : 0 ≤ ∑ i, entropy F i := sum_nonneg fun _ _ => entropy_nonneg F _
  simp [score, potential, massLog, h₁] at h
  linarith

/-- B.4.17. The optimizer is uniform on an actual subset of the given maps. -/
theorem exists_stable [Nonempty Q] {K : ℝ} {F : Finset (Q → Q)} (hF : F.Nonempty)
    (h : Fintype.card Q * log (Fintype.card Q) < K * log F.card) :
    ∃ U ⊆ F, 2 ≤ U.card ∧ Stable K U := by
  classical
  let family := F.powerset.filter fun C => C.Nonempty
  have hm : F ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), hF⟩
  obtain ⟨U, hu, hmax⟩ := exists_max_image family (score K) ⟨_, hm⟩
  have hsub := mem_powerset.mp (mem_filter.mp hu).1
  refine ⟨U, hsub, card_ge_two (mem_filter.mp hu).2
    ((score_pos hF h).trans_le (hmax F hm)), ?_⟩
  intro C hC hc
  exact hmax C (mem_filter.mpr ⟨mem_powerset.mpr (hC.trans hsub), hc⟩)

lemma Stable.subadditive {K : ℝ} {F C D : Finset (Q → Q)} (h : Stable K F)
    (hc : C.Nonempty) (hd : D.Nonempty) (hC : C ⊆ F) (hD : D ⊆ F)
    (hcard : (C.card : ℝ) + D.card = F.card) :
    potential K C + potential K D ≤ potential K F := by
  have hf : 0 < (F.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (hc.mono hC))
  have h₁ : potential K C ≤ score K F * C.card :=
    (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hc))).mp (h C hC hc)
  have h₂ : potential K D ≤ score K F * D.card :=
    (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hd))).mp (h D hD hd)
  apply (add_le_add h₁ h₂).trans
  rw [← mul_add, hcard, score, div_mul_cancel₀ _ hf.ne']

/-- B.4.18. Divide by |C| for the squared Hellinger estimate on the
conditional law at any nonempty subevent. -/
theorem Stable.helling {K : ℝ} {F C : Finset (Q → Q)} (h : Stable K F)
    (hK : 0 ≤ K) (hc : C.Nonempty) (hC : C ⊆ F) :
    ∑ i, ∑ y, hell (count C i y) ((C.card : ℝ) / F.card * count F i y) ≤
      K * (C.card * (1 + log ((F.card : ℝ) / C.card))) := by
  classical
  have hc' : 0 < (C.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hc)
  by_cases he : C = F
  · subst F
    simp [div_self hc'.ne', hell]
    positivity
  let D := F \ C
  have hd : D.Nonempty := sdiff_nonempty.mpr (fun h' => he (Subset.antisymm hC h'))
  have hd' : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hd)
  have hu : C ∪ D = F := union_sdiff_of_subset hC
  have hdis : Disjoint C D := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hcard : (C.card : ℝ) + D.card = F.card := by
    rw [← Nat.cast_add, ← card_union_of_disjoint hdis, hu]
  have hsum := sum_le_sum (s := univ) fun i _ =>
    entropy_split hc hd hcard (count_partition hdis hu) i
  rw [sum_sub_distrib, sum_sub_distrib] at hsum
  have hpot := h.subadditive hc hd hC sdiff_subset hcard
  unfold potential at hpot
  linarith [mul_le_mul_of_nonneg_left (split_cost hc' hd' hcard) hK]

end Cerny.Phase.Sampling
