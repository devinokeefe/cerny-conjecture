module

public import Cerny.RecordsCounts

/-!
# Part 1, R3. Integer-ratio test at finite size

Test the outputs of the second chart that receive at most k origins from
the first. Their number is at least |Z|−|X|/(k+1). One comparison word,
chosen for this set and the two uniform input laws, suffices.
-/

@[expose] public section

open Cerny

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} [DecidableEq σ] (A : DFA α σ)

theorem exists_light_outputs (X Z : Finset σ) (b : List α) (k : ℕ) :
    ∃ B ⊆ Z, (A.hits X b B).card ≤ k * B.card ∧
      (k + 1) * Z.card ≤ X.card + (k + 1) * B.card := by
  let f (x : σ) := A.evalFrom x b
  let F (z : σ) := (X.filter (fun x => f x = z)).card
  let B := Z.filter (fun z => F z ≤ k)
  have hb : B ⊆ Z := Finset.filter_subset _ _
  refine ⟨B, hb, ?_, ?_⟩
  · calc
      _ = ∑ z ∈ B, F z := (Finset.sum_card_fiberwise_eq_card_filter X B f).symm
      _ ≤ ∑ _z ∈ B, k := Finset.sum_le_sum fun _ hz => (Finset.mem_filter.mp hz).2
      _ = k * B.card := by simp [Nat.mul_comm]
  have hlow (z : σ) (hz : z ∈ Z \ B) : k + 1 ≤ F z := by
    obtain ⟨hz', hnot⟩ := Finset.mem_sdiff.mp hz
    exact Nat.lt_of_not_ge (fun h => hnot (Finset.mem_filter.mpr ⟨hz', h⟩))
  have hhigh : (k + 1) * (Z \ B).card ≤ X.card := by
    calc
      _ = ∑ _z ∈ Z \ B, (k + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ z ∈ Z \ B, F z := Finset.sum_le_sum hlow
      _ = (A.hits X b (Z \ B)).card := Finset.sum_card_fiberwise_eq_card_filter X _ f
      _ ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
  rw [← Finset.card_sdiff_add_card_eq_card hb, mul_add]
  exact Nat.add_le_add hhigh le_rfl

theorem hits_return_upper (X B : Finset σ) (a b : List α) (ha : A.act X a ⊆ X) :
    (A.hits X (a ++ b) B).card + (A.act X a).card ≤
      X.card + (A.hits X b B).card := by
  have he : A.hits X (a ++ b) B = A.hits X a (A.hits X b B) := by
    ext x
    simp only [mem_hits, evalFrom_of_append]
    exact ⟨fun h => ⟨h.1, ha (A.mem_act.mpr ⟨_, h.1, rfl⟩), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [he]
  simpa only [List.append_nil, act_nil] using A.card_hits_add_card_act_le X (A.hits X b B) a []

theorem hits_return_lower (Z B : Finset σ) (v : List α) (hb : B ⊆ Z)
    (hv : A.act Z v ⊆ Z) :
    B.card + (A.act Z v).card ≤ Z.card + (A.hits Z v B).card := by
  have hcov : A.act Z v ⊆ (Z \ B) ∪ A.act (A.hits Z v B) v := by
    intro y hy
    by_cases h : y ∈ B
    · obtain ⟨x, hx, rfl⟩ := A.mem_act.mp hy
      exact Finset.mem_union_right _ (A.mem_act.mpr ⟨x, A.mem_hits.mpr ⟨hx, h⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv hy, h⟩)
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h2 := A.card_act_le (A.hits Z v B) v
  have h3 := Finset.card_sdiff_add_card_eq_card hb
  omega

variable [Fintype σ]

/-- A single comparison word suffices for a fixed test set and suffix. -/
theorem WordComparison.select_fraction {A : DFA α σ} {L : ℕ} {q : ℝ} (h : A.WordComparison L q)
    (Z E D : Finset σ) (hz : Z.Nonempty) (b : List α) :
    ∃ v : List α, v.length ≤ L ∧
      q * (Z.card : ℝ) * (A.hits E (v ++ b) D).card ≤
        (E.card : ℝ) * (A.hits Z (v ++ b) D).card := by
  rcases E.eq_empty_or_nonempty with rfl | he
  · exact ⟨[], Nat.zero_le _, by simp [hits]⟩
  obtain ⟨Ω, hΩ, d, V, hl, hdom⟩ := h (FiniteLaw.uniformOn Z hz) (FiniteLaw.uniformOn E he)
  let f (y : σ) := flag (A.evalFrom y b ∈ D)
  have ht : q * (A.wordLaw d V (FiniteLaw.uniformOn E he)).mean f ≤
      (A.wordLaw d V (FiniteLaw.uniformOn Z hz)).mean f := by
    rw [FiniteLaw.mean, FiniteLaw.mean, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdom y) (flag_nonneg _)
  unfold f at ht
  rw [mean_hits_wordLaw, mean_hits_wordLaw] at ht
  have hZ : 0 < (Z.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hz
  have hE : 0 < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr he
  let a (i : Ω) := ((A.hits E (V i ++ b) D).card : ℝ)
  let c (i : Ω) := ((A.hits Z (V i ++ b) D).card : ℝ)
  have hmul : q * Z.card * d.mean a ≤ E.card * d.mean c := by
    change q * ((E.card : ℝ)⁻¹ * d.mean a) ≤ (Z.card : ℝ)⁻¹ * d.mean c at ht
    field_simp at ht
    linarith
  obtain ⟨i, hi⟩ := d.exists_le_mean (fun j => q * Z.card * a j - E.card * c j)
  rw [FiniteLaw.mean_sub, FiniteLaw.mul_mean, FiniteLaw.mul_mean] at hi
  exact ⟨V i, hl i, sub_nonpos.mp (hi.trans (sub_nonpos.mpr hmul))⟩

/-- An interval gap in the ratio forces positive scaled rank loss on a
single common comparison word. -/
theorem WordComparison.ratio_witness {A : DFA α σ} {L : ℕ} {q : ℝ}
    (hc : A.WordComparison L q) (hq : 0 ≤ q) (a b : List α) (k : ℕ)
    (hk : (k : ℝ) * A.rank b ≤ q * A.rank a) :
    ∃ v : List α, v.length ≤ L ∧
      (q * A.rank a - (k : ℝ) * A.rank b) * (((k : ℝ) + 1) * A.rank b - A.rank a) ≤
      ((k : ℝ) + 1) * (q * A.rank a * ((A.rank b : ℝ) - A.rank (b ++ (v ++ (a ++ b)))) +
        A.rank b * ((A.rank a : ℝ) - A.rank (a ++ (v ++ a)))) := by
  let X := A.fullImage a
  let Z := A.fullImage b
  obtain ⟨B, hb, hlow, hcard⟩ := A.exists_light_outputs X Z b k
  obtain ⟨v, hv, hprod⟩ := hc.select_fraction X Z B (A.fullImage_nonempty a) (a ++ b)
  refine ⟨v, hv, ?_⟩
  have hx : A.act X (v ++ a) ⊆ X := by
    rw [act_append]
    exact A.act_subset_fullImage _ _
  have hz : A.act Z (v ++ (a ++ b)) ⊆ Z := by
    rw [act_append, act_append]
    exact A.act_subset_fullImage _ _
  have hxu := A.hits_return_upper X B (v ++ a) b hx
  rw [List.append_assoc] at hxu
  have hzl := A.hits_return_lower Z B (v ++ (a ++ b)) hb hz
  let t := v ++ (a ++ b)
  let x := A.rank a
  let z := A.rank b
  let x' := A.rank (a ++ (v ++ a))
  let z' := A.rank (b ++ t)
  have hxr : ((A.hits X t B).card : ℝ) + x' ≤ (x : ℝ) + (k : ℝ) * B.card := by
    exact_mod_cast (show (A.hits X t B).card + x' ≤ x + k * B.card by
      unfold x' rank
      rw [fullImage_append]
      exact hxu.trans (Nat.add_le_add le_rfl hlow))
  have hzr : (B.card : ℝ) + z' ≤ (z : ℝ) + (A.hits Z t B).card := by
    exact_mod_cast (show B.card + z' ≤ z + (A.hits Z t B).card by
      unfold z' rank
      rw [fullImage_append]
      exact hzl)
  have hdx : ((k : ℝ) + 1) * z - x ≤ ((k : ℝ) + 1) * B.card := by
    rw [sub_le_iff_le_add, add_comm _ (x : ℝ)]
    exact_mod_cast hcard
  have hq' : 0 ≤ q * (x : ℝ) := mul_nonneg hq (Nat.cast_nonneg _)
  have hmid : (q * x - (k : ℝ) * z) * B.card ≤
      q * x * ((z : ℝ) - z') + z * ((x : ℝ) - x') := by
    change q * x * (A.hits Z t B).card ≤ (z : ℝ) * (A.hits X t B).card at hprod
    linarith only [hprod, mul_le_mul_of_nonneg_left hzr hq',
      mul_le_mul_of_nonneg_left hxr (Nat.cast_nonneg z)]
  have hqk : 0 ≤ q * x - (k : ℝ) * z := sub_nonneg.mpr hk
  have hkn : 0 ≤ (k : ℝ) + 1 := by positivity
  change (q * x - (k : ℝ) * z) * (((k : ℝ) + 1) * z - x) ≤
    ((k : ℝ) + 1) * (q * x * ((z : ℝ) - z') + z * ((x : ℝ) - x'))
  linarith only [mul_le_mul_of_nonneg_left hdx hqk, mul_le_mul_of_nonneg_left hmid hkn]

end DFA
