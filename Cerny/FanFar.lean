module

public import Cerny.SelectorColumn
public import Cerny.Fan
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Positivity

/-!
# Case B, Part 5.3. Making the initial pair distant

A short-word invariant test on a nonempty set defines a congruence
after column-span stabilization. Applied to sets of labels that can be
merged with a root after any affordable prefix, this replaces graph
distances and the sequential processing of graph edges.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {σ α : Type*} {A : DFA α σ} {a b x y z : σ} {B C H L : ℕ}

/-- A pair survives every common word in its budget. -/
def Far (A : DFA α σ) (a b : σ) (H : ℕ) : Prop :=
  ∀ w : List α, w.length ≤ H → A.evalFrom a w ≠ A.evalFrom b w

theorem Far.symm (h : Far A a b H) : Far A b a H :=
  fun w hw => (h w hw).symm

theorem Far.mono (h : Far A a b H) (hL : L ≤ H) : Far A a b L :=
  fun w hw => h w (hw.trans hL)

theorem Far.append (h : Far A a b H) {v : List α} (hv : v.length + L ≤ H) :
    Far A (A.evalFrom a v) (A.evalFrom b v) L := by
  intro w hw
  simpa only [DFA.evalFrom_of_append] using
    h (v ++ w) (by rw [List.length_append]; omega)

theorem merge_of_not_far (h : ¬ Far A a b H) :
    ∃ w : List α, w.length ≤ H ∧ A.evalFrom a w = A.evalFrom b w := by
  unfold Far at h
  push Not at h
  exact h

/-- A pair always has an affordable merger after reserving its budget. -/
def Near (A : DFA α σ) (H B : ℕ) (x y : σ) : Prop :=
  ∀ u : List α, u.length + B ≤ H → ∃ v : List α, v.length ≤ B ∧
    A.evalFrom x (u ++ v) = A.evalFrom y (u ++ v)

theorem Near.refl (A : DFA α σ) (H B : ℕ) (x : σ) : Near A H B x x :=
  fun _ _ => ⟨[], Nat.zero_le _, rfl⟩

theorem Near.symm (h : Near A H B x y) : Near A H B y x := by
  intro u hu
  obtain ⟨v, hv, he⟩ := h u hu
  exact ⟨v, hv, he.symm⟩

theorem Near.mono (h : Near A H B x y) (hle : B ≤ C) : Near A H C x y := by
  intro u hu
  obtain ⟨v, hv, he⟩ := h u (by omega)
  exact ⟨v, hv.trans hle, he⟩

/-- B5.3.1. One merger can be completed before the second is attempted. -/
theorem Near.trans (h : Near A H B x y) (g : Near A H C y z) : Near A H (B + C) x z := by
  intro u hu
  obtain ⟨v, hv, he⟩ := h u (by omega)
  obtain ⟨w, hw, he'⟩ := g (u ++ v) (by rw [List.length_append]; omega)
  refine ⟨v ++ w, by rw [List.length_append]; omega, ?_⟩
  rw [← List.append_assoc, DFA.evalFrom_of_append, he, ← DFA.evalFrom_of_append, he']

variable [Fintype σ] {β : ℝ}

/-- A congruence from the full future of a single Boolean test. -/
def stableRelation (A : DFA α σ) (S : Finset σ) : Setoid σ where
  r x y := ∀ w : List α, A.evalFrom x w ∈ S ↔ A.evalFrom y w ∈ S
  iseqv := ⟨fun _ _ => Iff.rfl, fun h w => (h w).symm,
    fun h g w => (h w).trans (g w)⟩

omit [Fintype σ] in
theorem stable_congruence (A : DFA α σ) (S : Finset σ) :
    A.IsCongruence (stableRelation A S) :=
  fun _ _ h i w => h (i :: w)

/-- B5.3.2. A nonempty cut unseparated by the pair's short images
has the size of a full congruence class or larger. -/
theorem cut_large (hc : A.LargeCongruences β) (hne : a ≠ b)
    {S : Finset σ} (hs : S.Nonempty)
    (h : ∀ v : List α, v.length < Fintype.card σ →
      (A.evalFrom a v ∈ S ↔ A.evalFrom b v ∈ S)) :
    β * Fintype.card σ ≤ (S.card : ℝ) := by
  classical
  let f := fun x => if x ∈ S then (1 : ℝ) else 0
  have hspan (g : σ → ℝ) (hg : g ∈ A.shortColumnSpan f (Fintype.card σ)) :
      g a = g b := by
    unfold DFA.shortColumnSpan at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      simp only [DFA.pullColumn_apply, f, h w hw]
    | zero => rfl
    | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]
    | smul t x _ hx => simp only [Pi.smul_apply, hx]
  have hab : (stableRelation A S).r a b := by
    intro w
    have hw := hspan _ (A.pullColumn_mem_shortColumnSpan f w)
    by_cases ha : A.evalFrom a w ∈ S <;> by_cases hb : A.evalFrom b w ∈ S <;>
      simp [DFA.pullColumn_apply, f, ha, hb] at hw ⊢
  have hne' : stableRelation A S ≠ ⊥ := by
    intro hbot
    rw [hbot] at hab
    exact hne hab
  obtain ⟨x, hx⟩ := hs
  have hclass := hc _ (stable_congruence A S) hne' x
  let g : {y : σ // (stableRelation A S).r x y} → ↥S :=
    fun y => ⟨y.val, (y.property []).mp hx⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun z : ↥S => z.val) h)
  refine hclass.trans (Nat.cast_le.mpr ?_)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

open scoped Classical in
def ball (A : DFA α σ) (H B : ℕ) (x : σ) : Finset σ :=
  Finset.univ.filter (Near A H B x)

@[simp] theorem mem_ball : y ∈ ball A H B x ↔ Near A H B x y := by
  classical
  simp [ball]

variable {K : ℕ}

/-- B5.3.3. Each additional merger budget adds a label until the
congruence lower bound is reached. -/
theorem ball_large (hc : A.LargeCongruences β) (hne : a ≠ b)
    (hk : (K : ℝ) < β * Fintype.card σ)
    (h : ∀ v : List α, v.length < Fintype.card σ →
      Near A H B (A.evalFrom a v) (A.evalFrom b v))
    (x : σ) :
    K + 1 ≤ (ball A H (K * B) x).card := by
  induction K with
  | zero =>
    exact Finset.card_pos.mpr ⟨x, mem_ball.mpr (Near.refl _ _ _ _)⟩
  | succ K ih =>
    have hK := ih ((Nat.cast_le.mpr (Nat.le_succ K)).trans_lt hk)
    rw [Nat.succ_mul]
    have hle : ball A H (K * B) x ⊆ ball A H (K * B + B) x :=
      fun _ hy => mem_ball.mpr ((mem_ball.mp hy).mono (Nat.le_add_right _ B))
    by_cases hs : ball A H (K * B) x = ball A H (K * B + B) x
    · rw [← hs]
      apply Nat.succ_le_of_lt
      apply (Nat.cast_lt (α := ℝ)).mp
      apply hk.trans_le
      refine cut_large hc hne ⟨x, mem_ball.mpr (Near.refl _ _ _ _)⟩ ?_
      intro v hv
      constructor
      · intro ha
        rw [hs]
        exact mem_ball.mpr ((mem_ball.mp ha).trans (h v hv))
      · intro hb
        rw [hs]
        exact mem_ball.mpr ((mem_ball.mp hb).trans (h v hv).symm)
    · exact Nat.succ_le_of_lt (hK.trans_lt (Finset.card_lt_card
        ⟨hle, fun he => hs (Finset.Subset.antisymm hle he)⟩))

/-- B5.3.4. Start the anchored-star analysis at a distant ordered pair. -/
theorem exists_far (hc : A.LargeCongruences β) (hne : a ≠ b)
    (hk : (K : ℝ) < β * Fintype.card σ)
    {R : Finset σ} (hdense : Fintype.card σ < R.card * (K + 1))
    (hp : A.Protected R (K * B + K * B)) :
    ∃ w : List α, w.length ≤ Fintype.card σ + (K * B + K * B) ∧
      Far A (A.evalFrom a w) (A.evalFrom b w) B := by
  classical
  by_contra hfail
  let H := K * B + K * B
  have h (v : List α) (hv : v.length < Fintype.card σ) :
      Near A H B (A.evalFrom a v) (A.evalFrom b v) := by
    intro u hu
    have hlen : (v ++ u).length ≤ Fintype.card σ + H := by
      rw [List.length_append]
      omega
    obtain ⟨w, hw, he⟩ := merge_of_not_far
      (fun he => hfail ⟨v ++ u, hlen, he⟩)
    refine ⟨w, hw, ?_⟩
    simpa only [DFA.evalFrom_of_append] using he
  have hn : (R : Set σ).PairwiseDisjoint (ball A H (K * B)) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hxz hyz
    obtain ⟨w, hw, he⟩ := ((mem_ball.mp hxz).trans (mem_ball.mp hyz).symm) [] (by simp [H])
    exact hxy (hp w hw hx hy he)
  have htotal : R.card * (K + 1) ≤ (R.biUnion (ball A H (K * B))).card := by
    rw [Finset.card_biUnion hn]
    simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum
      (s := R) (fun x _ => ball_large hc hne hk h x)
  exact hdense.not_ge (htotal.trans (Finset.card_le_univ _))

end Cerny.Fan
