module

public import Cerny.PhaseStatRun
public import Mathlib.Data.Set.Finite.List

/-!
# S2. Attainment on deterministic command lists
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat

variable {ι σ : Type*} [DecidableEq σ]

/-- S2.14. Bounded integer charge gives finitely many lists, even
when the empty word is an allowed command. -/
theorem finite_charge (ι : Type*) [Finite ι] {b : ℕ} (hb : 0 < b) (a : ℕ) :
    {S : List (List ι) | charge b S ≤ a}.Finite := by
  induction a with
  | zero =>
    apply (Set.finite_singleton ([] : List (List ι))).subset
    intro S hs
    cases S with
    | nil => exact rfl
    | cons v S =>
      change charge b (v :: S) ≤ 0 at hs
      rw [charge] at hs
      omega
  | succ a ih =>
    let f := fun p : List ι × List (List ι) => p.1 :: p.2
    have hp := ((List.finite_length_le ι (a+1)).prod ih).image f
    apply ((Set.finite_singleton ([] : List (List ι))).union hp).subset
    intro S hs
    cases S with
    | nil => exact Or.inl rfl
    | cons v S =>
      change charge b (v :: S) ≤ a + 1 at hs
      rw [charge] at hs
      refine Or.inr ⟨(v, S), ?_, rfl⟩
      exact ⟨by change v.length ≤ a + 1; omega, by change charge b S ≤ a; omega⟩

namespace Program

variable {A : DFA ι σ} {R : Finset σ} (M : Program A R)

def rank (S : List (List ι)) : ℝ := (run M.G S).imageRank A R

theorem rank_nil : M.rank [] = R.card := by
  simp only [rank, Draw.imageRank, run, Draw.mean_pure, DFA.act_nil]

theorem rank_pos (S : List (List ι)) : 0 < M.rank S :=
  zero_lt_one.trans_le ((run M.G S).imageRank_ge A M.nonempty)

theorem rank_le (S : List (List ι)) : M.rank S ≤ R.card :=
  (run M.G S).imageRank_le A R

theorem rank_append (S T : List (List ι)) :
    M.rank (S ++ T) = ((run M.G S).append (run M.G T)).imageRank A R := by
  rw [rank, Draw.imageRank, Draw.imageRank, mean_run_append, Draw.mean_append]

variable [Finite ι]

theorem exists_least (a : ℕ) (f : List (List ι) → ℝ) :
    ∃ S, M.Allows S ∧ charge M.b S ≤ a ∧
      ∀ T, M.Allows T → charge M.b T ≤ a → f S ≤ f T := by
  classical
  let F := (finite_charge ι M.base a).toFinset.filter M.Allows
  have hm (S : List (List ι)) : S ∈ F ↔ charge M.b S ≤ a ∧ M.Allows S :=
    by simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  obtain ⟨S, hs, hmin⟩ := F.exists_min_image f ⟨[], (hm _).mpr ⟨Nat.zero_le _, M.allows_nil⟩⟩
  exact ⟨S, ((hm _).mp hs).2, ((hm _).mp hs).1, fun T ht ha => hmin _ ((hm _).mpr ⟨ha, ht⟩)⟩

def best (a : ℕ) := (M.exists_least a M.rank).choose
def minimum (a : ℕ) : ℝ := M.rank (M.best a)

theorem best_allows (a : ℕ) : M.Allows (M.best a) :=
  (M.exists_least a M.rank).choose_spec.1

theorem best_cost (a : ℕ) : charge M.b (M.best a) ≤ a :=
  (M.exists_least a M.rank).choose_spec.2.1

theorem minimum_le {a : ℕ} {S : List (List ι)}
    (hs : M.Allows S) (ha : charge M.b S ≤ a) : M.minimum a ≤ M.rank S :=
  (M.exists_least a M.rank).choose_spec.2.2 S hs ha

end Program

end Cerny.Stat
