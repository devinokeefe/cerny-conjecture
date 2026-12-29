module

public import Cerny.RecordsLength
public import Mathlib.Data.Fintype.EquivFin

/-!
# Part 1.2. Reduction to a strongly connected automaton

The forward orbit of any reset output is closed under all letters and
strongly connected. A route for each original label puts all states into
that orbit at cost at most n(n−1). Relabeling the orbit does not change its
reset threshold.
-/

@[expose] public section

namespace DFA

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : DFA α σ)

theorem reindex_isReset_iff (e : σ ≃ τ) (w : List α) :
    (DFA.reindex e A).IsReset w ↔ A.IsReset w := by
  constructor
  · intro h x y
    simpa using h (e x) (e y)
  · intro h x y
    simpa only [DFA.evalFrom_reindex] using congrArg e (h (e.symm x) (e.symm y))

theorem Synchronizing.reindex {A : DFA α σ} (h : A.Synchronizing) (e : σ ≃ τ) :
    (DFA.reindex e A).Synchronizing := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, (A.reindex_isReset_iff e w).mpr hw⟩

theorem StronglyConnected.reindex {A : DFA α σ} (h : A.StronglyConnected) (e : σ ≃ τ) :
    (DFA.reindex e A).StronglyConnected := by
  intro x y
  obtain ⟨w, hw⟩ := h (e.symm x) (e.symm y)
  exact ⟨w, by simp [hw]⟩

theorem reindex_resetThreshold (e : σ ≃ τ) (h : A.Synchronizing) :
    (DFA.reindex e A).resetThreshold = A.resetThreshold := by
  apply le_antisymm
  · obtain ⟨w, hw, hl⟩ := A.exists_shortest_reset h
    exact ((DFA.reindex e A).resetThreshold_le ((A.reindex_isReset_iff e w).mpr hw)).trans_eq hl
  · obtain ⟨w, hw, hl⟩ := (DFA.reindex e A).exists_shortest_reset (h.reindex e)
    exact (A.resetThreshold_le ((A.reindex_isReset_iff e w).mp hw)).trans_eq hl

/-- Reachability, including by the empty word. -/
def Reaches (x y : σ) : Prop := ∃ w : List α, A.evalFrom x w = y

theorem Reaches.evalFrom {A : DFA α σ} {x y : σ} (h : A.Reaches x y) (v : List α) :
    A.Reaches x (A.evalFrom y v) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w ++ v, A.evalFrom_of_append x w v⟩

/-- The automaton induced on the forward orbit of x. -/
def orbitDFA (x : σ) : DFA α {y : σ // A.Reaches x y} where
  step y a := ⟨A.step y.val a, y.property.evalFrom [a]⟩
  start := ⟨x, [], rfl⟩
  accept := ∅

theorem orbitDFA_eval (x : σ) (y : {z : σ // A.Reaches x z}) (w : List α) :
    ((A.orbitDFA x).evalFrom y w).val = A.evalFrom y.val w := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih => exact ih ((A.orbitDFA x).step y a)

theorem orbitDFA_synchronizing (x : σ) (h : A.Synchronizing) :
    (A.orbitDFA x).Synchronizing := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, fun y z => Subtype.ext ?_⟩
  rw [orbitDFA_eval, orbitDFA_eval]
  exact hw _ _

theorem orbitDFA_strong (x : σ) {w : List α} (hw : ∀ y, A.evalFrom y w = x) :
    (A.orbitDFA x).StronglyConnected := by
  intro y z
  obtain ⟨v, hv⟩ := z.property
  refine ⟨w ++ v, Subtype.ext ?_⟩
  rw [orbitDFA_eval, evalFrom_of_append, hw]
  exact hv

variable [Fintype σ]

theorem enters_orbit (x : σ) (h : ∀ y, A.Reaches y x) (S : Finset σ) :
    ∃ u : List α, u.length ≤ S.card * (Fintype.card σ - 1) ∧
      ∀ y ∈ S, A.Reaches x (A.evalFrom y u) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨u, hu, hh⟩ := ih
    obtain ⟨v, hv, hl⟩ := A.exists_short_route (h (A.evalFrom a u))
    refine ⟨u ++ v, ?_, ?_⟩
    · rw [List.length_append, Finset.card_insert_of_notMem ha, Nat.succ_mul]
      omega
    intro y hy
    rw [evalFrom_of_append]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [hv]
      exact ⟨[], rfl⟩
    · exact (hh y hy).evalFrom v

theorem resetThreshold_le_orbit (x : σ) (h : ∀ y, A.Reaches y x)
    (hs : A.Synchronizing) :
    A.resetThreshold ≤ Fintype.card σ * (Fintype.card σ - 1) +
      (A.orbitDFA x).resetThreshold := by
  obtain ⟨u, hu, hi⟩ := A.enters_orbit x h Finset.univ
  rw [Finset.card_univ] at hu
  obtain ⟨v, hv, hl⟩ := (A.orbitDFA x).exists_shortest_reset (A.orbitDFA_synchronizing x hs)
  have hr : A.IsReset (u ++ v) := by
    intro y z
    have he := congrArg Subtype.val (hv ⟨_, hi y (Finset.mem_univ _)⟩ ⟨_, hi z (Finset.mem_univ _)⟩)
    rw [orbitDFA_eval, orbitDFA_eval] at he
    rw [evalFrom_of_append, evalFrom_of_append]
    exact he
  apply (A.resetThreshold_le hr).trans
  rw [List.length_append, hl]
  omega

/-- Reduction preserving the letter type. -/
theorem exists_strong_reduction (hs : A.Synchronizing) :
    ∃ j : ℕ, j ≤ Fintype.card σ ∧ ∃ B : DFA α (Fin j),
      B.StronglyConnected ∧ B.Synchronizing ∧
      A.resetThreshold ≤ Fintype.card σ * (Fintype.card σ - 1) + B.resetThreshold := by
  classical
  obtain ⟨w, hw⟩ := hs
  let x := A.evalFrom A.start w
  have hall (y : σ) : A.evalFrom y w = x := hw y A.start
  let e := Fintype.equivFin {y : σ // A.Reaches x y}
  have hcard := Fintype.card_le_of_injective (fun y : {y : σ // A.Reaches x y} => y.val)
    Subtype.val_injective
  have hs' : A.Synchronizing := ⟨w, hw⟩
  have hsync := A.orbitDFA_synchronizing x hs'
  refine ⟨_, hcard, DFA.reindex e (A.orbitDFA x),
    (A.orbitDFA_strong x hall).reindex e, hsync.reindex e, ?_⟩
  rw [reindex_resetThreshold _ _ hsync]
  exact A.resetThreshold_le_orbit x (fun y => ⟨w, hall y⟩) hs'

end DFA
