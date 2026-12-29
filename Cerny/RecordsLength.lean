module

public import Cerny.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Part 1.1. Short routes, unordered pairs and rank bounds

Only transition maps enter these bounds. A shortest exit from a set of states
cannot use the same state twice before leaving. We apply this both to the
automaton itself and to its action on unordered pairs.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} (A : DFA α σ)

/-- A shortest exit from B uses at most one letter per state of B. -/
theorem exists_short_exit (x : σ) (B : Finset σ)
    (h : ∃ w : List α, A.evalFrom x w ∉ B) :
    ∃ w : List α, A.evalFrom x w ∉ B ∧ w.length ≤ B.card := by
  classical
  have hex : ∃ k : ℕ, ∃ w : List α, A.evalFrom x w ∉ B ∧ w.length = k := by
    obtain ⟨w, hw⟩ := h
    exact ⟨_, w, hw, rfl⟩
  obtain ⟨w, hw, hlen⟩ := Nat.find_spec hex
  have hmin (v : List α) (hv : A.evalFrom x v ∉ B) : w.length ≤ v.length :=
    hlen.trans_le (Nat.find_min' hex ⟨v, hv, rfl⟩)
  have hb (i : Fin w.length) : A.evalFrom x (w.take i) ∈ B := by
    by_contra h'
    have := hmin _ h'
    rw [List.length_take] at this
    omega
  let f : Fin w.length → B := fun i => ⟨_, hb i⟩
  have hlt (i j : Fin w.length) (hij : i < j) : f i ≠ f j := by
    intro he
    have he' : A.evalFrom x (w.take i) = A.evalFrom x (w.take j) :=
      congrArg Subtype.val he
    have hshort := hmin (w.take i ++ w.drop j) (by
      rw [evalFrom_of_append, he', ← evalFrom_of_append, List.take_append_drop]
      exact hw)
    rw [List.length_append, List.length_take, List.length_drop] at hshort
    omega
  have hi : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact (hlt _ _ hl he).elim
    · rfl
    · exact (hlt _ _ hl he.symm).elim
  refine ⟨w, hw, ?_⟩
  simpa using Fintype.card_le_of_injective f hi

variable [Fintype σ]

theorem exists_short_route {x y : σ} (h : ∃ w : List α, A.evalFrom x w = y) :
    ∃ w : List α, A.evalFrom x w = y ∧ w.length ≤ Fintype.card σ - 1 := by
  classical
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw, hl⟩ := A.exists_short_exit x (Finset.univ.erase y)
    ⟨v, by simp [hv]⟩
  exact ⟨w, by simpa using hw, by simpa using hl⟩

theorem StronglyConnected.short_route {A : DFA α σ} (h : A.StronglyConnected) (x y : σ) :
    ∃ w : List α, A.evalFrom x w = y ∧ w.length ≤ Fintype.card σ - 1 :=
  A.exists_short_route (h x y)

section Pairs

variable [DecidableEq σ]

/-- Automaton on finite subsets with the direct-image action. -/
def imageDFA : DFA α (Finset σ) where
  step S a := A.act S [a]
  start := {A.start}
  accept := ∅

omit [Fintype σ] in
theorem imageDFA_eval (S : Finset σ) (w : List α) :
    A.imageDFA.evalFrom S w = A.act S w := by
  induction w generalizing S with
  | nil => exact (A.act_nil S).symm
  | cons a w ih =>
    rw [evalFrom_cons, ih]
    exact (A.act_append S [a] w).symm

omit [Fintype σ] in
theorem card_act_pair (x y : σ) (w : List α) :
    (A.act {x, y} w).card = 2 ↔ A.evalFrom x w ≠ A.evalFrom y w := by
  by_cases he : A.evalFrom x w = A.evalFrom y w
  · simp [act, he]
  · simp [act, he]

end Pairs

/-- A mergeable pair has a merging word of length at most n choose two. -/
theorem exists_short_pair {x y : σ} (h : ∃ w : List α, A.evalFrom x w = A.evalFrom y w) :
    ∃ w : List α, A.evalFrom x w = A.evalFrom y w ∧
      w.length ≤ (Fintype.card σ).choose 2 := by
  classical
  obtain ⟨v, hv⟩ := h
  let B := (Finset.univ : Finset σ).powersetCard 2
  have hmem (w : List α) : A.imageDFA.evalFrom {x, y} w ∈ B ↔
      A.evalFrom x w ≠ A.evalFrom y w := by
    simp [B, imageDFA_eval, A.card_act_pair]
  obtain ⟨w, hw, hl⟩ := A.imageDFA.exists_short_exit {x, y} B
    ⟨v, by simp [hmem, hv]⟩
  exact ⟨w, by simpa [hmem] using hw, by simpa [B, Finset.card_powersetCard] using hl⟩

theorem Synchronizing.short_pair {A : DFA α σ} (h : A.Synchronizing) (x y : σ) :
    ∃ w : List α, A.evalFrom x w = A.evalFrom y w ∧
      w.length ≤ (Fintype.card σ).choose 2 := by
  obtain ⟨w, hw⟩ := h
  exact A.exists_short_pair ⟨w, hw x y⟩

section ResetBounds

variable [DecidableEq σ]

theorem rank_append_lt_of_merge (w v : List α) {x y : σ}
    (hx : x ∈ A.fullImage w) (hy : y ∈ A.fullImage w)
    (hne : x ≠ y) (he : A.evalFrom x v = A.evalFrom y v) :
    A.rank (w ++ v) < A.rank w := by
  rw [rank, fullImage_append, rank]
  apply lt_of_le_of_ne (A.card_act_le _ _)
  intro heq
  exact hne ((A.card_act_eq_iff _ _).mp heq hx hy he)

/-- Starting at any image, repeatedly applying the unordered-pair bound gives
a reset bound which charges only the remaining distinct outputs. -/
theorem resetThreshold_le_rank (h : A.Synchronizing) (w : List α) :
    A.resetThreshold ≤ w.length + (A.rank w - 1) * (Fintype.card σ).choose 2 := by
  suffices haux : ∀ k : ℕ, ∀ v : List α, A.rank v ≤ k + 1 →
      A.resetThreshold ≤ v.length + k * (Fintype.card σ).choose 2 by
    exact haux _ w (by omega)
  intro k
  induction k with
  | zero =>
    intro v hv
    have h1 : A.rank v = 1 := by have := A.rank_pos v; omega
    simpa using A.resetThreshold_le ((A.isReset_iff_rank_eq_one v).mpr h1)
  | succ k ih =>
    intro v hv
    by_cases hl : A.rank v ≤ k + 1
    · have := ih v hl
      rw [Nat.succ_mul]
      omega
    have h' : 1 < (A.fullImage v).card := show 1 < A.rank v by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h'
    obtain ⟨u, hu, hlen⟩ := h.short_pair x y
    have hlt := A.rank_append_lt_of_merge v u hx hy hxy hu
    have hrec := ih (v ++ u) (by omega)
    rw [List.length_append] at hrec
    rw [Nat.succ_mul]
    omega

theorem resetThreshold_le_minRank (h : A.Synchronizing) (t : ℕ) :
    A.resetThreshold ≤ t + (A.minRank t - 1) * (Fintype.card σ).choose 2 := by
  obtain ⟨w, hw, he⟩ := A.exists_minRank t
  have := A.resetThreshold_le_rank h w
  rw [he] at this
  omega

end ResetBounds

theorem resetThreshold_le_pairs (h : A.Synchronizing) :
    A.resetThreshold ≤ (Fintype.card σ - 1) * (Fintype.card σ).choose 2 := by
  classical
  simpa using A.resetThreshold_le_rank h []

end DFA
