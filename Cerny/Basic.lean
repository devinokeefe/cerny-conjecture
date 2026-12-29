module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Setoid.Basic

/-!
# Words, ranks and price minimization

We use Mathlib's complete deterministic automaton. Neither acceptance nor
the choice of start state enters synchronization. States and letters may
live in different universes. All word actions use left-to-right evaluation.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} (A : DFA α σ)

/-- A word resets the automaton if all states have the same output. -/
def IsReset (w : List α) : Prop :=
  ∀ x y, A.evalFrom x w = A.evalFrom y w

def Synchronizing : Prop := ∃ w, A.IsReset w

def StronglyConnected : Prop := ∀ x y, ∃ w, A.evalFrom x w = y

/-- A transition congruence. No condition is imposed on accepting states. -/
def IsCongruence (r : Setoid σ) : Prop :=
  ∀ x y, r.r x y → ∀ a, r.r (A.step x a) (A.step y a)

theorem IsCongruence.evalFrom {A : DFA α σ} {r : Setoid σ} (h : A.IsCongruence r)
    (w : List α) {x y : σ} (hxy : r.r x y) :
    r.r (A.evalFrom x w) (A.evalFrom y w) := by
  induction w generalizing x y with
  | nil => exact hxy
  | cons a w ih => exact ih (h x y hxy a)

theorem exists_reset_length (h : A.Synchronizing) :
    ∃ k : ℕ, ∃ w : List α, A.IsReset w ∧ w.length = k := by
  obtain ⟨w, hw⟩ := h
  exact ⟨_, w, hw, rfl⟩

/-- The length of a shortest reset word, with value zero for a nonsynchronizing DFA. -/
noncomputable def resetThreshold : ℕ := by
  classical
  exact if h : A.Synchronizing then Nat.find (A.exists_reset_length h) else 0

theorem exists_shortest_reset (h : A.Synchronizing) :
    ∃ w : List α, A.IsReset w ∧ w.length = A.resetThreshold := by
  classical
  rw [resetThreshold, dite_eq_left h]
  exact Nat.find_spec (A.exists_reset_length h)

theorem resetThreshold_le {w : List α} (hw : A.IsReset w) :
    A.resetThreshold ≤ w.length := by
  classical
  have h : A.Synchronizing := ⟨w, hw⟩
  rw [resetThreshold, dite_eq_left h]
  exact Nat.find_min' (A.exists_reset_length h) ⟨w, hw, rfl⟩

/-- Protection means simultaneous injectivity for every word within the budget. -/
def Protected (S : Finset σ) (L : ℕ) : Prop :=
  ∀ w : List α, w.length ≤ L → Set.InjOn (fun x => A.evalFrom x w) ↑S

section Finite

variable [Fintype σ]

open scoped Classical in
/-- Every class of every congruence other than equality occupies at least
the specified fraction of the state set. -/
def LargeCongruences (β : ℝ) : Prop :=
  ∀ r : Setoid σ, A.IsCongruence r → r ≠ ⊥ → ∀ x : σ,
    β * Fintype.card σ ≤ (Fintype.card {y : σ // r.r x y} : ℝ)

include A in
theorem card_pos : 0 < Fintype.card σ :=
  Fintype.card_pos_iff.mpr ⟨A.start⟩

end Finite

section Images

variable [DecidableEq σ]

/-- Image of a finite state set under a word. -/
def act (S : Finset σ) (w : List α) : Finset σ :=
  S.image (fun x => A.evalFrom x w)

@[simp] theorem mem_act {S : Finset σ} {w : List α} {y : σ} :
    y ∈ A.act S w ↔ ∃ x ∈ S, A.evalFrom x w = y := Finset.mem_image

@[simp] theorem act_nil (S : Finset σ) : A.act S [] = S := by
  ext x
  simp

theorem act_append (S : Finset σ) (w v : List α) :
    A.act S (w ++ v) = A.act (A.act S w) v := by
  simp only [act, Finset.image_image, Function.comp_def, evalFrom_of_append]

theorem act_mono {S T : Finset σ} (h : S ⊆ T) (w : List α) :
    A.act S w ⊆ A.act T w := Finset.image_subset_image h

theorem card_act_le (S : Finset σ) (w : List α) : (A.act S w).card ≤ S.card :=
  Finset.card_image_le

theorem card_act_eq_iff (S : Finset σ) (w : List α) :
    (A.act S w).card = S.card ↔ Set.InjOn (fun x => A.evalFrom x w) ↑S :=
  Finset.card_image_iff

variable [Fintype σ]

/-- Image of the entire state set. -/
def fullImage (w : List α) : Finset σ := A.act Finset.univ w

/-- Number of distinct outputs. -/
def rank (w : List α) : ℕ := (A.fullImage w).card

@[simp] theorem mem_fullImage {w : List α} {y : σ} :
    y ∈ A.fullImage w ↔ ∃ x, A.evalFrom x w = y := by
  simp [fullImage]

theorem fullImage_nonempty (w : List α) : (A.fullImage w).Nonempty :=
  ⟨A.evalFrom A.start w, A.mem_fullImage.mpr ⟨A.start, rfl⟩⟩

@[simp] theorem fullImage_nil : A.fullImage [] = Finset.univ := A.act_nil _

theorem fullImage_append (w v : List α) :
    A.fullImage (w ++ v) = A.act (A.fullImage w) v :=
  A.act_append _ w v

theorem act_subset_fullImage (S : Finset σ) (w : List α) :
    A.act S w ⊆ A.fullImage w := A.act_mono (Finset.subset_univ S) w

theorem fullImage_append_subset (w v : List α) :
    A.fullImage (w ++ v) ⊆ A.fullImage v := by
  rw [fullImage_append]
  exact A.act_subset_fullImage _ _

@[simp] theorem rank_nil : A.rank [] = Fintype.card σ := by simp [rank]

theorem rank_pos (w : List α) : 0 < A.rank w :=
  Finset.card_pos.mpr (A.fullImage_nonempty w)

theorem rank_le_card (w : List α) : A.rank w ≤ Fintype.card σ :=
  Finset.card_le_univ _

theorem rank_append_le_left (w v : List α) : A.rank (w ++ v) ≤ A.rank w := by
  rw [rank, fullImage_append]
  exact A.card_act_le _ _

theorem rank_append_le_right (w v : List α) : A.rank (w ++ v) ≤ A.rank v :=
  Finset.card_le_card (A.fullImage_append_subset w v)

theorem isReset_iff_rank_eq_one (w : List α) : A.IsReset w ↔ A.rank w = 1 := by
  rw [rank, Finset.card_eq_one]
  constructor
  · intro h
    refine ⟨A.evalFrom A.start w, ?_⟩
    ext y
    rw [mem_fullImage, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      exact h x A.start
    · rintro rfl
      exact ⟨_, rfl⟩
  · rintro ⟨y, hy⟩ x z
    have he (q : σ) : A.evalFrom q w = y := by
      have hq := (A.mem_fullImage (w := w)).mpr ⟨q, rfl⟩
      rwa [hy, Finset.mem_singleton] at hq
    exact (he x).trans (he z).symm

theorem exists_rank_length (t : ℕ) :
    ∃ r : ℕ, ∃ w : List α, w.length ≤ t ∧ A.rank w = r :=
  ⟨_, [], Nat.zero_le _, rfl⟩

/-- Minimum rank among words of length at most the budget. -/
noncomputable def minRank (t : ℕ) : ℕ := by
  classical
  exact Nat.find (A.exists_rank_length t)

theorem exists_minRank (t : ℕ) :
    ∃ w : List α, w.length ≤ t ∧ A.rank w = A.minRank t := by
  classical
  exact Nat.find_spec (A.exists_rank_length t)

theorem minRank_le {w : List α} {t : ℕ} (hw : w.length ≤ t) : A.minRank t ≤ A.rank w := by
  classical
  exact Nat.find_min' (A.exists_rank_length t) ⟨w, hw, rfl⟩

theorem minRank_antitone : Antitone A.minRank := by
  intro s t h
  obtain ⟨w, hw, he⟩ := A.exists_minRank s
  rw [← he]
  exact A.minRank_le (hw.trans h)

theorem minRank_pos (t : ℕ) : 0 < A.minRank t := by
  obtain ⟨w, _, he⟩ := A.exists_minRank t
  rw [← he]
  exact A.rank_pos w

theorem minRank_le_card (t : ℕ) : A.minRank t ≤ Fintype.card σ :=
  (A.minRank_le (w := []) (Nat.zero_le t)).trans (A.rank_le_card _)

/-- Global optimality, with no restriction on comparison words. -/
def PriceMinimizer (price : ℝ) (w : List α) : Prop :=
  ∀ v : List α, (A.rank w : ℝ) + price * w.length ≤ (A.rank v : ℝ) + price * v.length

end Images

end DFA
