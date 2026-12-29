module

public import Cerny.CorrectionMask

/-!
# S2. Transporting sparse cohit graphs through an independent word

For a fixed output x and word V, one choice of lift is enough to bound
all y with no nonedge lift together. Missing outputs are included in the
same bound. The argument uses only the conditional law of the input set.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse

open Finset

variable {σ ι Ω Λ : Type*} [DecidableEq σ] [Fintype Ω] [Fintype Λ]
    (A : DFA ι σ) (U : Finset σ) (t : FiniteLaw Ω) (T : Ω → Finset σ)
    (e : FiniteLaw Λ) (V : Λ → List ι)

def lifted (i : Ω × Λ) := A.act (T i.1) (V i.2)

def linked (c : ℝ) (x y : σ) (w : List ι) : Prop :=
  ∃ u ∈ U, A.evalFrom u w = x ∧ ∃ v ∈ U, A.evalFrom v w = y ∧ c ≤ joint t T u v

/-- S2(8a). The event is a union over all lifts. At each fixed word,
any one successful pair provides the same conditional lower bound. -/
theorem linked_le (c : ℝ) (x y : σ) :
    c * e.prob (fun i => linked A U t T c x y (V i)) ≤
      joint (t.prod e) (lifted A T V) x y := by
  unfold joint FiniteLaw.prob
  rw [← e.mul_mean, t.mean_prod]
  rw [t.mean_comm e (fun i j => flag (x ∈ lifted A T V (i,j) ∧ y ∈ lifted A T V (i,j)))]
  apply e.mean_mono
  intro j
  by_cases h : linked A U t T c x y (V j)
  · rw [flag_of_true h, mul_one]
    obtain ⟨u, _, hu, v, _, hv, huv⟩ := h
    apply huv.trans
    apply t.mean_mono
    intro i
    exact flag_mono fun hi =>
      ⟨A.mem_act.mpr ⟨u, hi.1, hu⟩, A.mem_act.mpr ⟨v, hi.2, hv⟩⟩
  · rw [flag_of_false h, mul_zero]
    exact t.mean_nonneg fun i => flag_nonneg _

/-- The event charges one output to the omissions from the full set
or to the graph at a single lift in U. -/
def charged (R : Finset σ) (c : ℝ) (x y : σ) (w : List ι) : Prop :=
  x ∈ A.act U w ∧ y ∉ A.act (R \ U) w ∧ ¬ linked A U t T c x y w

theorem hit_full {R : Finset σ} (ht : ∀ i, T i ⊆ R) (x : σ) :
    (t.prod e).prob (fun i => x ∈ lifted A T V i) ≤
      e.prob (fun i => x ∈ A.act R (V i)) := by
  rw [FiniteLaw.prob, t.mean_prod]
  apply t.mean_le
  intro i
  exact e.prob_mono fun j hx => A.act_mono (ht i) (V j) hx

theorem spill (R : Finset σ) (x : σ) (s : ℝ)
    (h : ∀ u ∈ R, e.prob (fun i => A.evalFrom u (V i) = x) ≤ s) :
    e.prob (fun i => x ∈ A.act R (V i)) ≤ (R.card : ℝ) * s := by
  simp only [A.mem_act]
  apply (e.prob_exists_le_sum R (fun u i => A.evalFrom u (V i) = x)).trans
  exact (sum_le_sum h).trans_eq (by simp)

theorem charged_le_cover (R : Finset σ) (c : ℝ) (x y : σ) :
    e.prob (fun i => x ∈ A.act R (V i)) ≤
      e.prob (fun i => charged A U t T R c x y (V i)) +
      (e.prob (fun i => x ∈ A.act (R \ U) (V i)) +
      (e.prob (fun i => y ∈ A.act (R \ U) (V i)) +
        e.prob (fun i => linked A U t T c x y (V i)))) := by
  let F := fun i => charged A U t T R c x y (V i)
  let P := fun i => x ∈ A.act (R \ U) (V i)
  let Q := fun i => y ∈ A.act (R \ U) (V i)
  let J := fun i => linked A U t T c x y (V i)
  have h (i : Λ) (h : x ∈ A.act R (V i)) : F i ∨ P i ∨ Q i ∨ J i := by
    by_cases hP : P i
    · exact .inr (.inl hP)
    by_cases hQ : Q i
    · exact .inr (.inr (.inl hQ))
    by_cases hJ : J i
    · exact .inr (.inr (.inr hJ))
    obtain ⟨u, hu, he⟩ := A.mem_act.mp h
    have hu' : u ∈ U := by
      by_contra hn
      exact hP (A.mem_act.mpr ⟨u, mem_sdiff.mpr ⟨hu, hn⟩, he⟩)
    exact .inl ⟨A.mem_act.mpr ⟨u, hu', he⟩, hQ, hJ⟩
  apply (e.prob_mono h).trans
  apply (e.prob_or_le F (fun i => P i ∨ Q i ∨ J i)).trans
  apply add_le_add le_rfl
  apply (e.prob_or_le P (fun i => Q i ∨ J i)).trans
  exact add_le_add le_rfl (e.prob_or_le Q J)

/-- S2(8b). Counting at a fixed V, with no choice over its distribution. -/
theorem charged_count (R X : Finset σ) {c L E : ℝ} (w : List ι)
    (hg : ∀ u ∈ U, ((graph U t T c u).card : ℝ) ≤ L)
    (hL : 0 ≤ L) (he : ((X \ A.act R w).card : ℝ) ≤ E)
    (x : σ) (S : Finset σ) (hs : ∀ y ∈ S, y ∈ X ∧ x ≠ y) :
    ∑ y ∈ S, flag (charged A U t T R c x y w) ≤ E + L := by
  classical
  by_cases h : x ∈ A.act U w
  · obtain ⟨u, hu, hu'⟩ := A.mem_act.mp h
    let D := graph U t T c u
    have ha : S.filter (fun y => charged A U t T R c x y w) ⊆
        (X \ A.act R w) ∪ A.act D w := by
      intro y hy
      obtain ⟨hy, _, hn, hq⟩ := mem_filter.mp hy
      obtain ⟨hy', hxy⟩ := hs y hy
      by_cases hr : y ∈ A.act R w
      · obtain ⟨v, hv, hv'⟩ := A.mem_act.mp hr
        have hvu : v ∈ U := by
          by_contra hvu
          exact hn (A.mem_act.mpr ⟨v, mem_sdiff.mpr ⟨hv, hvu⟩, hv'⟩)
        have hne : u ≠ v := by
          rintro rfl
          exact hxy (hu'.symm.trans hv')
        have hl : joint t T u v < c :=
          lt_of_not_ge fun h => hq ⟨u, hu, hu', v, hvu, hv', h⟩
        exact mem_union_right _ (A.mem_act.mpr ⟨v, mem_graph.mpr ⟨hvu, hne, hl⟩, hv'⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy', hr⟩)
    rw [flag_sum]
    apply le_trans _ (add_le_add he (hg u hu))
    exact_mod_cast ((card_le_card ha).trans (card_union_le _ _)).trans
      (Nat.add_le_add le_rfl (A.card_act_le D w))
  · have h0 (y : σ) : ¬ charged A U t T R c x y w := fun hy => h hy.1
    have hE := (Nat.cast_nonneg _).trans he
    simpa only [flag_of_false (h0 _), sum_const_zero] using add_nonneg hE hL

/-- S2(8c). Transfer both bounds to the retained chart. The initial set
may contain points of R outside U. Their images hit any one retained
label with probability at most a. -/
theorem lift_evidence (R X : Finset σ) {r c a L E : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hr : 4 * a ≤ r)
    (ht : ∀ i, T i ⊆ R)
    (hg : ∀ u ∈ U, ((graph U t T c u).card : ℝ) ≤ L) (hL : 0 ≤ L)
    (he : ∀ i, ((X \ A.act R (V i)).card : ℝ) ≤ E)
    (hs : ∀ x ∈ X, r ≤ (t.prod e).prob (fun i => x ∈ lifted A T V i))
    (hb : ∀ x ∈ X, e.prob (fun i => x ∈ A.act (R \ U) (V i)) ≤ a) :
    Evidence X (t.prod e) (lifted A T V) r (c * a) ((E + L) / a) := by
  refine ⟨hs, fun x hx => ?_⟩
  let S := graph X (t.prod e) (lifted A T V) (c * a) x
  have hm (y : σ) (hy : y ∈ S) : y ∈ X ∧ x ≠ y :=
    ⟨(mem_graph.mp hy).1, (mem_graph.mp hy).2.1⟩
  have hl (y : σ) (hy : y ∈ S) : a ≤ e.prob (fun i => charged A U t T R c x y (V i)) := by
    have hp := ((hr.trans (hs x hx)).trans (hit_full A t T e V ht x)).trans
      (charged_le_cover A U t T e V R c x y)
    have hj : e.prob (fun i => linked A U t T c x y (V i)) < a :=
      lt_of_mul_lt_mul_left
        ((linked_le A U t T e V c x y).trans_lt (mem_graph.mp hy).2.2) hc.le
    linarith only [hp, hj, hb x hx, hb y (hm y hy).1]
  rw [le_div_iff₀ ha, mul_comm]
  apply (charge_count S e (fun y i => charged A U t T R c x y (V i)) a hl).trans
  exact e.mean_le fun i => charged_count A U t T R X (V i) hg hL (he i) x S hm

end Cerny.Sparse
