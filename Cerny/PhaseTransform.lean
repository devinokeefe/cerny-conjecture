module

public import Cerny.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# B.2. Shortest representatives for history transformations

The maximizing simplex is finite even before the cutoff. If a longer
representative is used during translation, its length can only increase
the subtracted history cost.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

variable {ι Q : Type*} (A : DFA ι Q)

/-- Realizable state transformations. -/
def Transform := {f : Q → Q // ∃ w : List ι, (fun x => A.evalFrom x w) = f}

instance [Fintype Q] : Fintype (Transform A) := by
  classical
  unfold Transform
  infer_instance

def transform (w : List ι) : Transform A := ⟨_, w, rfl⟩

instance : Nonempty (Transform A) := ⟨transform A []⟩

namespace Transform

variable {A}

def act (f : Transform A) : Q → Q := f.val

lemma has_rep (f : Transform A) :
    ∃ n : ℕ, ∃ w : List ι, w.length = n ∧ (fun x => A.evalFrom x w) = f.act := by
  obtain ⟨w, hw⟩ := f.property
  exact ⟨_, w, rfl, hw⟩

open scoped Classical in
def cost (f : Transform A) : ℕ := Nat.find f.has_rep

theorem representative (f : Transform A) :
    ∃ w : List ι, w.length = f.cost ∧ (fun x => A.evalFrom x w) = f.act := by
  classical
  exact Nat.find_spec f.has_rep

theorem cost_le (w : List ι) : (transform A w).cost ≤ w.length := by
  classical
  exact Nat.find_min' (transform A w).has_rep ⟨w, rfl, rfl⟩

lemma realizes_append (f : Transform A) (g : List ι) :
    ∃ w : List ι, w.length = f.cost + g.length ∧
      (fun x => A.evalFrom x w) = fun x => A.evalFrom (f.act x) g := by
  obtain ⟨z, hz, he⟩ := f.representative
  refine ⟨z ++ g, by simp [hz], ?_⟩
  funext x
  rw [DFA.evalFrom_of_append, ← he]

def shift (f : Transform A) (g : List ι) : Transform A :=
  ⟨fun x => A.evalFrom (f.act x) g, by
    obtain ⟨w, _, hw⟩ := f.realizes_append g
    exact ⟨w, hw⟩⟩

@[simp] lemma shift_apply (f : Transform A) (g : List ι) (x : Q) :
    (f.shift g).act x = A.evalFrom (f.act x) g := rfl

/-- B.2.35. Translation uses at most the unreduced concatenation cost. -/
theorem shift_cost (f : Transform A) (g : List ι) :
    (f.shift g).cost ≤ f.cost + g.length := by
  classical
  exact Nat.find_min' (f.shift g).has_rep (f.realizes_append g)

end Transform

@[simp] lemma transform_apply (w : List ι) (x : Q) :
    (transform A w).act x = A.evalFrom x w := rfl

@[simp] lemma transform_nil_cost : (transform A []).cost = 0 :=
  Nat.eq_zero_of_le_zero (Transform.cost_le [])

end Cerny.Phase
