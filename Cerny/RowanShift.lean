module

public import Cerny.RowanVisits
public import Cerny.RecordsCounts

/-!
# Rowan (4). Charging an exceptional draw

A halving of the mark count pays one unit from the logarithmic
potential. Otherwise seeing only exceptional outputs requires at least
half of all marked origins to enter the exceptional set.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Finset Real Stat

def potential {σ : Type*} (S : Finset σ) := 4 * log (S.card + 1 : ℝ)

theorem potential_nonneg {σ : Type*} (S : Finset σ) : 0 ≤ potential S := by
  unfold potential
  exact mul_nonneg (by norm_num) (log_nonneg (by simp))

theorem potential_mono {σ : Type*} {S T : Finset σ} (h : T.card ≤ S.card) :
    potential T ≤ potential S := by
  exact mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr h) le_rfl)) (by norm_num)

theorem potential_drop {σ : Type*} {S T : Finset σ} (hs : S.Nonempty)
    (h : 2 * T.card ≤ S.card) :
    1 + potential T ≤ potential S := by
  have h₁ : 3 * (T.card + 1 : ℝ) ≤ 2 * (S.card + 1 : ℝ) := by
    have ht : 0 < S.card := card_pos.mpr hs
    exact_mod_cast (show 3 * (T.card + 1) ≤ 2 * (S.card + 1) by omega)
  have hp : 0 < (S.card + 1 : ℝ) := by positivity
  have hq : 0 < (T.card + 1 : ℝ) := by positivity
  have hr : (T.card + 1 : ℝ) / (S.card + 1) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hp (by norm_num)]
    linarith only [h₁]
  have hl := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at hl
  unfold potential
  linarith only [hr, hl]

variable {σ ι : Type*} [DecidableEq σ]
    (A : DFA ι σ) {S T : Finset σ} (H : Finset σ)

theorem shift_bound (v : List ι) (hs : S.Nonempty) (h : T ⊆ A.act S v) :
    flag (T ⊆ H) + potential T ≤ potential S +
      (2 / (S.card : ℝ)) * (A.hits S v H).card := by
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hpot : potential T ≤ potential S :=
    potential_mono ((card_le_card h).trans (A.card_act_le S v))
  by_cases ht : 2*T.card ≤ S.card
  · apply (add_le_add (flag_le_one _) le_rfl).trans
    exact (potential_drop hs ht).trans (le_add_of_nonneg_right (by positivity))
  by_cases he : T ⊆ H
  · have ht' : T ⊆ A.act (A.hits S v H) v := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := A.mem_act.mp (h hx)
      exact A.mem_act.mpr ⟨y, A.mem_hits.mpr ⟨hy, he hx⟩, rfl⟩
    have hu := (card_le_card ht').trans (A.card_act_le _ v)
    rw [flag_of_true he, add_comm 1]
    apply add_le_add hpot
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
    exact_mod_cast (show S.card ≤ 2 * (A.hits S v H).card by omega)
  · rw [flag_of_false he, zero_add]
    exact hpot.trans (le_add_of_nonneg_right (by positivity))

theorem mean_hits (G : Draw ι) {γ : ℝ}
    (h : ∀ x, G.law.prob (fun i => A.evalFrom x (G.word i) ∈ H) ≤ γ)
    (S : Finset σ) :
    G.law.mean (fun i => ((A.hits S (G.word i) H).card : ℝ)) ≤ S.card * γ := by
  simp_rw [← A.sum_flag_hits]
  rw [G.law.mean_sum S (fun x i => flag (A.evalFrom x (G.word i) ∈ H))]
  exact (sum_le_sum fun x _ => h x).trans_eq (by simp)

theorem shift_mean (G : Draw ι) {γ : ℝ}
    (hγ : ∀ x, G.law.prob (fun i => A.evalFrom x (G.word i) ∈ H) ≤ γ)
    (hs : S.Nonempty) (T : G.Ω → Finset σ) (hT : ∀ i, T i ⊆ A.act S (G.word i)) :
    G.law.mean (fun i => flag (T i ⊆ H) + potential (T i)) ≤ potential S + 2*γ := by
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  apply (G.law.mean_mono fun i => shift_bound A H (G.word i) hs (hT i)).trans
  rw [G.law.mean_add, G.law.mean_const, G.law.mul_mean]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (mean_hits A H G hγ S) (by positivity :
    0 ≤ 2 / (S.card : ℝ))).trans
  rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']

/-- Every mark is tested against a single fixed exceptional set H. -/
theorem outside_visits [Fintype σ] (G : Draw ι) {γ : ℝ}
    (hγ : ∀ x, G.law.prob (fun i => A.evalFrom x (G.word i) ∈ H) ≤ γ)
    (M : List ι → Finset σ) (hm : ∀ w v, M (w ++ v) ⊆ A.act (M w) v)
    (N : ℕ) :
    let step := fun (i : G.Ω) (w : List ι) => G.word i ++ w
    let active := fun w => (M w).Nonempty
    (1 - 2*γ) * duration G.law step active N [] ≤ 1 + 4 * log (Fintype.card σ + 1 : ℝ) +
      visits G.law step active (fun w => flag (¬M w ⊆ H)) N [] := by
  intro step active
  let shift := fun (i : G.Ω) (w : List ι) => w ++ G.word i
  have ha (i : G.Ω) (w : List ι) (h : active (shift i w)) : active w := by
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy, _⟩ := A.mem_act.mp (hm w (G.word i) hx)
    exact ⟨y, hy⟩
  let bad := fun w => flag (M w ⊆ H)
  let good := fun w => flag (¬M w ⊆ H)
  have hq := visits_telescope G.law step active shift
    (fun _ _ _ => (List.append_assoc _ _ _).symm) ha
    (g := bad) (f := fun w => potential (M w)) (a := 2*γ)
    (fun _ => flag_nonneg _) (fun _ => potential_nonneg _)
    (fun w h => shift_mean A H G hγ h (fun i => M (shift i w)) (fun i => hm w (G.word i)))
    N [] (fun _ => List.append_nil _)
  have he : (fun w => bad w + good w) = fun _ => (1 : ℝ) := by
    funext w
    by_cases h : M w ⊆ H <;> simp [bad, good, h]
  have hsum := visits_add G.law step active bad good N []
  rw [he, ← duration_visits] at hsum
  have hb : bad [] ≤ 1 := flag_le_one _
  have hp : potential (M []) ≤ 4 * log (Fintype.card σ + 1 : ℝ) :=
    mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (add_le_add (Nat.cast_le.mpr (card_le_univ _)) le_rfl)) (by norm_num)
  change _ ≤ _ + visits G.law step active good N []
  linarith only [hsum, hq, hb, hp]

end Cerny.Rowan
