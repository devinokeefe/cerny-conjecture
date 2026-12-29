module

public import Cerny.PhaseDiffuseTrim

/-!
# G5a. Clean cells before the first lazy update
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Stat Finset

variable {n D k L Q : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y Z : Finset (Fin n)} {u v : List ι} {π : Equiv.Perm (Fin n)}
    {G : Draw ι} {r ρ S : ℝ} {M : Fin n → Fin n → ℝ}

/-- Clean physical preimages under the sparse mixer. Each selected
terminal fibre consists entirely of uniquely transported origins. -/
theorem initial_cells (a : Input A Y u Z k S) (g : Rowan.Route A Y G L D ρ)
    (ht : Rowan.thinOn A Y G k r) (hr : 0 ≤ r) :
    ∃ C : G.Ω → Finset (Fin n), (∀ i, C i ⊆ Z) ∧
      (∀ i, ∀ z ∈ C i, (cell A Y (G.word i ++ u) z).card = k) ∧
      (∀ i, Z.card - (C i).card ≤ 2*D) ∧
      (∀ x y, G.law.prob (fun i => adjacent A Y (G.word i ++ u) (C i) x y) ≤ r) ∧
      ∀ i x, x ∈ Y → A.evalFrom x (G.word i ++ u) ∈ C i →
        UniqueOrigin Y (fun z => A.evalFrom z (G.word i)) x := by
  classical
  choose π hp using fun i => complete (g.returns i) (g.loss i)
  let C : G.Ω → Finset (Fin n) := fun i => trim A Y (G.word i) (π i) u Z
  refine ⟨C, fun _ => trim_subset, fun i => (hp i).trim_size a.size,
    fun i => (hp i).trim_loss _ _, ?_, ?_⟩
  swap
  · intro i x hx hz y hy he
    change A.evalFrom y (G.word i) = A.evalFrom x (G.word i) at he
    have hyz : A.evalFrom y (G.word i ++ u) ∈ C i := by
      rw [DFA.evalFrom_of_append, he, ← DFA.evalFrom_of_append]
      exact hz
    exact (π i).injective ((trim_agree hy hyz).symm.trans (he.trans (trim_agree hx hz)))
  intro x y
  by_cases hxy : x ∈ Y ∧ y ∈ Y
  swap
  · apply le_trans _ hr
    apply FiniteLaw.mean_le
    intro i
    exact (flag_of_false (show ¬adjacent A Y (G.word i ++ u) (C i) x y from
      fun h => hxy ⟨h.1, h.2.1⟩)).le
  let V := fun z => if A.evalFrom z u ∈ Z then cell A Y u (A.evalFrom z u) else ∅
  have hv (z : Fin n) : (V z).card ≤ k := by
    unfold V
    split
    · exact (a.size _ ‹_›).le
    exact Nat.zero_le _
  apply le_trans _ (ht x hxy.1 y hxy.2 V hv)
  apply G.law.mean_mono
  intro j
  apply flag_mono
  intro h
  obtain ⟨⟨_, hy, _, he, hz⟩, hd⟩ := (hp j).trim_adjacent h
  refine ⟨hd, ?_⟩
  rw [trim_agree h.1 h.2.2.2.2, trim_agree h.2.1
    (show A.evalFrom y (G.word j ++ u) ∈ C j by rw [← h.2.2.2.1]; exact h.2.2.2.2)]
  unfold V
  rw [ite_eq_left hz]
  exact mem_filter.mpr ⟨hy, he.symm⟩

end Cerny.Diffuse
