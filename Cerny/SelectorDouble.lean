module

public import Cerny.SelectorColumn
public import Cerny.SelectorPrivate
public import Mathlib.Data.Fintype.Sum

/-!
# Case B, Part 3.2. The doubled short-word test

A linear identity on two state copies extends from lengths below 2n
to the entire word set. For a forced hit at one coordinate this gives
a short witness disproving any proposed identity that fails on a reset.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} (A : DFA α σ)

/-- The disjoint union of two identical copies of the transition system. -/
def twoCopies : DFA α (σ ⊕ σ) where
  start := Sum.inl A.start
  step x a := Sum.map (fun y => A.step y a) (fun y => A.step y a) x
  accept := ∅

@[simp] theorem twoCopies_inl (x : σ) (w : List α) :
    A.twoCopies.evalFrom (.inl x) w = .inl (A.evalFrom x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (A.step x a)

@[simp] theorem twoCopies_inr (x : σ) (w : List α) :
    A.twoCopies.evalFrom (.inr x) w = .inr (A.evalFrom x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (A.step x a)

variable [Fintype σ]

theorem double_test (S : Finset σ) (t : σ) (f g : σ → ℝ)
    (h : ∀ v : List α, v.length < 2 * Fintype.card σ →
      ∑ x ∈ S, f (A.evalFrom x v) = g (A.evalFrom t v)) (w : List α) :
    ∑ x ∈ S, f (A.evalFrom x w) = g (A.evalFrom t w) := by
  let C : σ ⊕ σ → ℝ := Sum.elim f g
  have he (u : σ ⊕ σ → ℝ)
      (hu : u ∈ A.twoCopies.shortColumnSpan C (Fintype.card (σ ⊕ σ))) :
      ∑ x ∈ S, u (.inl x) = u (.inr t) := by
    unfold shortColumnSpan at hu
    induction hu using Submodule.span_induction with
    | mem u hm =>
      obtain ⟨v, hv, rfl⟩ := hm
      rw [Fintype.card_sum, ← two_mul] at hv
      simpa only [pullColumn_apply, twoCopies_inl, twoCopies_inr, C,
        Sum.elim_inl, Sum.elim_inr] using h v hv
    | zero => simp
    | add u v _ _ ih jh => simp only [Pi.add_apply, Finset.sum_add_distrib, ih, jh]
    | smul a u _ ih => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ih]
  simpa only [pullColumn_apply, twoCopies_inl, twoCopies_inr, C,
    Sum.elim_inl, Sum.elim_inr] using he _ (A.twoCopies.pullColumn_mem_shortColumnSpan C w)

variable [DecidableEq σ] {A}

theorem exists_failed_double_test (hc : A.StronglyConnected) (hs : A.Synchronizing)
    {b : List α} {p : σ} (hp : p ∈ A.fullImage b)
    {D S : Finset σ} (hd : p ∉ D) (hne : S.Nonempty) (t : σ) :
    ∃ v : List α, v.length < 2 * Fintype.card σ ∧
      (∑ x ∈ S, if A.evalFrom x (v ++ b) = p then (1 : ℝ) else 0) ≠
        (if A.evalFrom t (v ++ b) ∈ D then (1 : ℝ) else 0) := by
  obtain ⟨y, hy⟩ := A.mem_fullImage.mp hp
  obtain ⟨w, hw⟩ := hs
  obtain ⟨u, hu⟩ := hc (A.evalFrom A.start w) y
  have hr (x : σ) : A.evalFrom x (w ++ u) = y := by
    rw [evalFrom_of_append, hw x A.start, hu]
  by_contra! hn
  have he := A.double_test S t (fun x => if A.evalFrom x b = p then 1 else 0)
    (fun x => if A.evalFrom x b ∈ D then 1 else 0)
    (fun v hv => by simpa only [evalFrom_of_append] using hn v hv) (w ++ u)
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  simp only [hr, hy, ite_true, ite_eq_right hd, Finset.sum_const, nsmul_eq_mul, mul_one] at he
  exact hpos.ne' he

end DFA
