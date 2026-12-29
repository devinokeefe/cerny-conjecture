module

public import Cerny.FanPacking
public import Cerny.FanFar
public import Cerny.RecordsLength
public import Cerny.SelectorPrivate

/-!
# Case B, Part 5.2. Directed stars and the reverse packing

After routing a star to every root, pull back a coalescing cell. The
opposite star can support the entire predecessor mass scaled by the
unused capacity of that cell. The inequality is valid at zero unused
capacity.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} [Fintype σ] {A : DFA α σ} {a b x y z : σ}
    {B L T H t j : ℕ} {C D : Finset σ}

open scoped Classical in
/-- Opposite endpoints of short words with first endpoint fixed. -/
def star (A : DFA α σ) (a b : σ) (t : ℕ) (x : σ) : Finset σ :=
  Finset.univ.filter fun y => ∃ v : List α, v.length ≤ t ∧
    A.evalFrom a v = x ∧ A.evalFrom b v = y

@[simp] theorem mem_star : y ∈ star A a b t x ↔
    ∃ v : List α, v.length ≤ t ∧ A.evalFrom a v = x ∧ A.evalFrom b v = y := by
  classical
  simp [star]

theorem star_swap : y ∈ star A a b t x ↔ x ∈ star A b a t y := by
  simp only [mem_star]
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

theorem star_mono (hl : t ≤ H) : star A a b t x ⊆ star A a b H x := by
  intro y hy
  obtain ⟨v, hv, ha, hb⟩ := mem_star.mp hy
  exact mem_star.mpr ⟨v, hv.trans hl, ha, hb⟩

theorem star_start (A : DFA α σ) (a b : σ) (t : ℕ) :
    b ∈ star A a b t a :=
  mem_star.mpr ⟨[], Nat.zero_le _, rfl, rfl⟩

theorem star_nonempty (hc : A.StronglyConnected) (ht : Fintype.card σ ≤ t)
    (a b x : σ) : (star A a b t x).Nonempty := by
  obtain ⟨v, hv, hl⟩ := hc.short_route a x
  exact ⟨_, mem_star.mpr ⟨v, by omega, hv, rfl⟩⟩

theorem star_append (hy : y ∈ star A a b t x) {v : List α} (hl : t + v.length ≤ H) :
    A.evalFrom y v ∈ star A a b H (A.evalFrom x v) := by
  obtain ⟨w, hw, ha, hb⟩ := mem_star.mp hy
  exact mem_star.mpr ⟨w ++ v, by rw [List.length_append]; omega,
    by rw [DFA.evalFrom_of_append, ha], by rw [DFA.evalFrom_of_append, hb]⟩

theorem star_far (hy : y ∈ star A a b t x) (hf : Far A a b B) (hl : t + H ≤ B) :
    Far A x y H := by
  obtain ⟨w, hw, rfl, rfl⟩ := mem_star.mp hy
  exact hf.append (by omega)

open scoped Classical in
/-- Roots having at least one opponent in a specified cell. -/
def pred (A : DFA α σ) (a b : σ) (t : ℕ) (C : Finset σ) : Finset σ :=
  Finset.univ.filter fun x => ∃ y ∈ C, y ∈ star A a b t x

@[simp] theorem mem_pred : x ∈ pred A a b t C ↔ ∃ y ∈ C, y ∈ star A a b t x := by
  classical
  simp [pred]

theorem pred_to_star {h : List α} (hl : t + h.length ≤ H)
    (hc : ∀ u ∈ C, A.evalFrom u h = y) (hx : x ∈ pred A a b t C) :
    A.evalFrom x h ∈ star A b a H y := by
  obtain ⟨u, hu, he⟩ := mem_pred.mp hx
  rw [← hc u hu]
  exact star_append (star_swap.mp he) hl

theorem pred_disjoint (hf : Far A a b B) (hl : t + L ≤ B) (hc : Cell A L C) :
    Disjoint (pred A a b t C) C := by
  obtain ⟨w, hw, y, he⟩ := hc
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨u, hu, hh⟩ := mem_pred.mp hx
  exact star_far hh hf hl w hw ((he x hx').trans (he u hu).symm)

/-- Failure of the distant-output alternative, without any condition
on whether the input pair itself can merge. -/
def Trapped (A : DFA α σ) (a b : σ) (B T : ℕ) : Prop :=
  ∀ v : List α, v.length ≤ B → ¬Far A (A.evalFrom a v) (A.evalFrom b v) T

omit [Fintype σ] in
theorem Trapped.symm (h : Trapped A a b B T) : Trapped A b a B T :=
  fun v hv hf => h v hv hf.symm

variable [DecidableEq σ]

/-- B5.2.1. Any subset of predecessors coalescing under a continuation
can be adjoined to the target cell within B + T letters. -/
theorem Trapped.union (h : Trapped A a b B T)
    {v : List α} (hl : t + v.length ≤ B)
    (hc : ∀ u ∈ C, A.evalFrom u v = y)
    (hd : ∀ u ∈ D, A.evalFrom u v = z)
    (hs : D ⊆ pred A a b t C) : Cell A (B + T) (D ∪ C) := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.empty_union]
    exact ⟨v, by omega, y, hc⟩
  obtain ⟨d, hmem⟩ := hne
  obtain ⟨e, he, hy⟩ := mem_pred.mp (hs hmem)
  obtain ⟨w, hw, ha, hb⟩ := mem_star.mp hy
  obtain ⟨r, hr, heq⟩ := merge_of_not_far (h (w ++ v)
    (by rw [List.length_append]; omega))
  rw [DFA.evalFrom_of_append, A.evalFrom_of_append b, ha, hb,
    hd _ hmem, hc _ he] at heq
  refine ⟨v ++ r, by rw [List.length_append]; omega, A.evalFrom y r, ?_⟩
  intro u hu
  rw [DFA.evalFrom_of_append]
  rcases Finset.mem_union.mp hu with h₁ | h₂
  · rwa [hd _ h₁]
  · rw [hc _ h₂]

variable {m : σ → ℝ}

/-- B5.2.2. The reverse star bound, including the case of a saturated
cell. No division by residual capacity is made. -/
theorem Trapped.pred_mass (h : Trapped A a b B T) (hf : Far A a b B)
    (hm : Feasible A (B + T) m) {v : List α} (hv : v.length ≤ L)
    (hc : ∀ u ∈ C, A.evalFrom u v = y) (hl : t + L + j ≤ B) :
    (∑ x ∈ pred A a b t C, m x) ≤
      (optimum A j (star A b a (t + L) y)).value * (1 - ∑ x ∈ C, m x) := by
  let I := pred A a b t C
  let r := restrictRow I m
  have hr : ∀ x, 0 ≤ r x := by
    intro x
    unfold r restrictRow
    split
    · exact hm.nonneg x
    · exact le_rfl
  have hs : rowSupport (A.pushRow v r) ⊆ star A b a (t + L) y := by
    have hr' : rowSupport r ⊆ I := support_subset_iff.mpr fun x hx => ite_eq_right hx
    refine (pushRow_support v hr').trans ?_
    intro z hz
    obtain ⟨x, hx, rfl⟩ := A.mem_act.mp hz
    exact pred_to_star (Nat.add_le_add_left hv t) hc hx
  have ht : (∑ x, A.pushRow v r x) = ∑ x ∈ I, m x := by
    rw [DFA.pushRow_sum]
    simp [r, restrictRow]
  change (∑ x ∈ I, m x) ≤ _
  rw [← ht]
  refine Packing.dominates _ ⟨push_nonneg A v hr, ?_⟩ hs
  rintro F ⟨w, hw, z, hz⟩
  let D := (Finset.univ.filter (fun x => A.evalFrom x v ∈ F)).filter (· ∈ I)
  have hd : D ⊆ I := fun _ hx => (Finset.mem_filter.mp hx).2
  have hd' (x : σ) (hx : x ∈ D) : A.evalFrom x (v ++ w) = z := by
    rw [DFA.evalFrom_of_append]
    exact hz _ (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hc' (x : σ) (hx : x ∈ C) : A.evalFrom x (v ++ w) = A.evalFrom y w := by
    rw [DFA.evalFrom_of_append, hc x hx]
  have hu := hm.bound _ (h.union (by rw [List.length_append]; omega) hc' hd' hd)
  have hn : Disjoint D C :=
    Disjoint.mono_left hd (pred_disjoint hf (by omega : t + L ≤ B) ⟨v, hv, y, hc⟩)
  rw [Finset.sum_union hn] at hu
  rw [push_on]
  unfold r restrictRow
  rw [← Finset.sum_filter]
  exact le_sub_iff_add_le.mpr hu

end Cerny.Fan
