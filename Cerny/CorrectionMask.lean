module

public import Cerny.RecordsCounts
public import Cerny.CorrectionTransport

/-!
# S2. Collision counts on a finite chart

The random set may have elements outside the chart. Loss is charged
on the entire set, so there is no need to condition on containment.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse

open Finset

variable {σ ι Ω : Type*} [DecidableEq σ] [Fintype Ω]
    (A : DFA ι σ) (X : Finset σ) (d : FiniteLaw Ω) (D : Ω → Finset σ)

/-- Expected loss on D after a common command. -/
def loss (v : List ι) : ℝ :=
  d.mean fun i => ((D i).card : ℝ) - (A.act (D i) v).card

/-- Probability of both labels occurring in the same draw. -/
def joint (x y : σ) : ℝ := d.prob fun i => x ∈ D i ∧ y ∈ D i

omit [DecidableEq σ] in
theorem joint_symm (x y : σ) : joint d D x y = joint d D y x := by
  simp only [joint, and_comm]

open scoped Classical in
/-- The graph records precisely the pairs with small cohit probability. -/
def graph (c : ℝ) (x : σ) : Finset σ :=
  X.filter fun y => x ≠ y ∧ joint d D x y < c

@[simp] theorem mem_graph {X : Finset σ} {d : FiniteLaw Ω} {D : Ω → Finset σ} {c : ℝ} {x y : σ} :
    y ∈ graph X d D c x ↔ y ∈ X ∧ x ≠ y ∧ joint d D x y < c := Finset.mem_filter

theorem graph_symm {c : ℝ} {x y : σ} (hx : x ∈ X) (hy : y ∈ X) :
    y ∈ graph X d D c x ↔ x ∈ graph X d D c y := by
  simp only [mem_graph, hx, hy, joint_symm d D x y, ne_comm, true_and]

/-- A quantitative version of the two incidence estimates in S2(3). -/
structure Evidence (r c L : ℝ) : Prop where
  single : ∀ x ∈ X, r ≤ d.prob (fun i => x ∈ D i)
  pairs : ∀ x ∈ X, ((graph X d D c x).card : ℝ) ≤ L

/-- Origins with an unlisted collision, as in the first line of S2(2). -/
def unlisted (G : σ → Finset σ) (v : List ι) : Finset σ :=
  X.filter fun x => ∃ y ∈ X, x ≠ y ∧ y ∉ G x ∧ A.evalFrom x v = A.evalFrom y v

/-- Origins in fibres of size strictly larger than j. -/
def heavy (j : ℕ) (v : List ι) : Finset σ :=
  X.filter fun x => j < (X.filter fun y => A.evalFrom y v = A.evalFrom x v).card

theorem heavy_subset (j : ℕ) (v : List ι) : heavy A X j v ⊆ X := filter_subset _ _

theorem heavy_many (j : ℕ) (v : List ι) :
    (j + 1) * (A.act (heavy A X j v) v).card ≤ (heavy A X j v).card := by
  let H := heavy A X j v
  let f := fun x => A.evalFrom x v
  have hm (z : σ) (hz : z ∈ H.image f) :
      j + 1 ≤ (H.filter fun y => f y = z).card := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hx' : j < (X.filter fun y => f y = f x).card := (mem_filter.mp hx).2
    apply Nat.le_trans hx'
    apply card_le_card
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hy, ?_⟩, he⟩
    change j < (X.filter fun t => f t = f y).card
    rwa [he]
  calc
    _ = ∑ _z ∈ H.image f, (j + 1) := by simp [H, f, DFA.act, Nat.mul_comm]
    _ ≤ ∑ z ∈ H.image f, (H.filter fun y => f y = z).card := sum_le_sum hm
    _ = _ := (card_eq_sum_card_image f H).symm

theorem heavy_one (v : List ι) :
    X.card - (A.act X v).card ≤ (heavy A X 1 v).card := by
  let S := X \ heavy A X 1 v
  have hinj : Set.InjOn (fun x => A.evalFrom x v) ↑S := by
    intro x hx y hy he
    by_contra hne
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    have hy' := (mem_sdiff.mp hy).1
    exact hn (mem_filter.mpr ⟨hx, one_lt_card.mpr
      ⟨x, mem_filter.mpr ⟨hx, rfl⟩, y, mem_filter.mpr ⟨hy', he.symm⟩, hne⟩⟩)
  have hu : S.card ≤ (A.act X v).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card (A.act_mono sdiff_subset v)
  have hh : S.card + (heavy A X 1 v).card = X.card :=
    card_sdiff_add_card_eq_card (heavy_subset A X 1 v)
  omega

omit [DecidableEq σ] in
theorem flag_sum (P : σ → Prop) [DecidablePred P] :
    (∑ x ∈ X, flag (P x)) = ((X.filter P).card : ℝ) := by
  calc
    _ = ∑ x ∈ X, if P x then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : P x <;> simp [hx]
    _ = _ := by simp

omit [DecidableEq σ] in
/-- A pointwise probability lower bound charges the expected number of hits. -/
theorem charge_count (P : σ → Ω → Prop) (r : ℝ) (h : ∀ x ∈ X, r ≤ d.prob (P x)) :
    r * X.card ≤ d.mean (fun i => ∑ x ∈ X, flag (P x i)) := by
  rw [d.mean_sum X (fun x i => flag (P x i))]
  calc
    _ = ∑ _x ∈ X, r := by simp [mul_comm]
    _ ≤ _ := sum_le_sum h

/-- S2(2a). Count ordered origins with at least one unlisted collision. -/
theorem unlisted_le (c : ℝ) (v : List ι) :
    c * (unlisted A X (graph X d D c) v).card ≤ 2 * loss A d D v := by
  classical
  let S := unlisted A X (graph X d D c) v
  let P := fun x i => x ∈ D i ∧ ∃ y ∈ D i, x ≠ y ∧ A.evalFrom x v = A.evalFrom y v
  have hp (x : σ) (hx : x ∈ S) : c ≤ d.prob (P x) := by
    obtain ⟨_, y, hy, hne, hn, he⟩ := mem_filter.mp hx
    have hl : c ≤ joint d D x y :=
      le_of_not_gt fun h => hn (mem_graph.mpr ⟨hy, hne, h⟩)
    exact hl.trans (d.prob_mono fun _i hi => ⟨hi.1, y, hi.2, hne, he⟩)
  apply (charge_count S d P c hp).trans
  rw [loss, ← d.mul_mean]
  apply d.mean_mono
  intro i
  rw [flag_sum]
  obtain ⟨I, hi, hu⟩ := remove_bad_origins (D i) ∅ (fun y => A.evalFrom y v)
  have hs : S.filter (fun x => P x i) ⊆ I := by
    intro x hx
    obtain ⟨_, ho, y, hy, hne, he⟩ := mem_filter.mp hx
    exact Classical.byContradiction fun h => hne ((hu x ho h).1 y hy he.symm).symm
  have hI : I.card ≤ 2 * ((D i).card - (A.act (D i) v).card) := by
    simpa only [card_empty, Nat.add_zero, DFA.act] using hi
  rw [← Nat.cast_sub (A.card_act_le (D i) v)]
  exact_mod_cast (card_le_card hs).trans hI

variable {X d D} {r c L : ℝ}

/-- S2(2b). Each large fibre contributes its marginal mass except at most one
point. The lower bound requires no independence of the labels within D. -/
theorem Evidence.heavy_le (z : Evidence X d D r c L) (j : ℕ) (v : List ι) :
    (r - 1 / ((j : ℝ) + 1)) * (heavy A X j v).card ≤ loss A d D v := by
  let H := heavy A X j v
  have hh (x : σ) (hx : x ∈ H) : r ≤ d.prob (fun i => x ∈ D i) :=
    z.single x (heavy_subset A X j v hx)
  have h0 : r * H.card ≤ loss A d D v + (A.act H v).card := by
    apply (charge_count H d (fun x i => x ∈ D i) r hh).trans
    rw [loss, ← d.mean_const ((A.act H v).card : ℝ), ← d.mean_add]
    apply d.mean_mono
    intro i
    rw [flag_sum]
    have hs : H.filter (fun x => x ∈ D i) ⊆ A.hits (D i) [] H := by
      intro x hx
      obtain ⟨hx, hx'⟩ := mem_filter.mp hx
      exact A.mem_hits.mpr ⟨hx', hx⟩
    have hr : ((H.filter fun x => x ∈ D i).card : ℝ) + (A.act (D i) v).card ≤
        ((D i).card : ℝ) + (A.act H v).card := by
      have hc := (Nat.add_le_add_right (card_le_card hs) _).trans
        (A.card_hits_add_card_act_le (D i) H [] v)
      simp only [List.nil_append] at hc
      exact_mod_cast hc
    linarith only [hr]
  have hm : ((j : ℝ) + 1) * (A.act H v).card ≤ (H.card : ℝ) := by
    exact_mod_cast heavy_many A X j v
  have hl : ((A.act H v).card : ℝ) ≤ 1 / ((j : ℝ) + 1) * H.card := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact hm
  change _ * (H.card : ℝ) ≤ _
  linarith only [h0, hl]

end Cerny.Sparse
