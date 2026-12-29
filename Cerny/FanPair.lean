module

public import Cerny.Fan
public import Cerny.FanCounting
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Case B, §6.2. Reverse reconstruction for sparse pair tests

After the first endpoint is routed to a low-multiplicity encoding, its
terminal value leaves at most K choices. A sparse relation leaves at most
D possibilities for the second endpoint. Its terminal value then determines
the branch, since the fan survives the entire remaining command.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {α σ : Type*} {s L J K D : ℕ}

/-- A test prescribes two initial labels and one list per first output. -/
abbrev PairTest (σ : Type*) (D : ℕ) :=
  {t : σ × σ × (σ → Finset σ) // ∀ x, (t.2.2 x).card ≤ D}

variable {A : DFA α σ}

/-- Apply the word to every input. -/
def transition (A : DFA α σ) (w : List α) (x : σ) : σ := A.evalFrom x w

/-- The required failure event, restricted to distinct terminal labels. -/
def pairBad (A : DFA α σ) (t : PairTest σ D) (w : List α) : Prop :=
  A.evalFrom t.val.1 w ≠ A.evalFrom t.val.2.1 w ∧
    A.evalFrom t.val.2.1 w ∈ t.val.2.2 (A.evalFrom t.val.1 w)

/-- The finite fan and routing data used by reverse reconstruction. -/
structure PairRoutes (A : DFA α σ) (s L J K : ℕ) where
  command : σ → σ → Fin s → List α
  cost : ∀ a b j, (command a b j).length ≤ L
  code : σ → σ
  first : ∀ a b, a ≠ b → ∀ j, A.evalFrom a (command a b j) = code a
  prelist : ∀ v : List α, v.length ≤ J * L → ∀ z, ∃ U : Finset σ,
    U.card ≤ K ∧ ∀ a, A.evalFrom (code a) v = z → a ∈ U
  second : ∀ a b, a ≠ b → ∀ v : List α, v.length ≤ J * L →
    Function.Injective (fun j => A.evalFrom b (command a b j ++ v))

namespace PairRoutes

variable (P : PairRoutes A s L J K)

def branch (D : ℕ) : BranchRule α (PairTest σ D) s L where
  bad := pairBad A
  step t w := P.command (A.evalFrom t.val.1 w) (A.evalFrom t.val.2.1 w)
  length _ _ _ := P.cost _ _ _

/-- B6.2.5. A finite set of at most one compatible command for each
possible pair of current endpoints. -/
def candidates (v : List α) (z a b : σ) : Finset (List α) := by
  classical
  exact (Finset.univ.filter fun j => a ≠ b ∧
    A.evalFrom b (P.command a b j ++ v) = z).image (P.command a b)

theorem mem_candidates {v : List α} {z a b : σ} {u : List α} :
    u ∈ P.candidates v z a b ↔
      ∃ j, (a ≠ b ∧ A.evalFrom b (P.command a b j ++ v) = z) ∧ P.command a b j = u := by
  classical
  simp [candidates]

theorem candidates_le {v : List α} (hv : v.length ≤ J * L) (z a b : σ) :
    (P.candidates v z a b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu w hw
  obtain ⟨i, ⟨hab, hi⟩, rfl⟩ := P.mem_candidates.mp hu
  obtain ⟨j, ⟨_, hj⟩, rfl⟩ := P.mem_candidates.mp hw
  rw [P.second _ _ hab v hv (hi.trans hj.symm)]

/-- B6.2.6. Recover the menu of compatible commands from the terminal
transformation, prescribed suffix, and test alone. -/
theorem compatible (t : PairTest σ D) (z : σ → σ) (v : List α)
    (hv : v.length ≤ J * L) :
    ∃ U : Finset (List α), U.card ≤ K * D ∧ (∀ u ∈ U, u.length ≤ L) ∧
      ∀ w, pairBad A t w → ∀ j, transition A (w ++ (P.branch D).step t w j ++ v) = z →
        (P.branch D).step t w j ∈ U := by
  classical
  obtain ⟨S, hs, hpre⟩ := P.prelist v hv (z t.val.1)
  let C := P.candidates v (z t.val.2.1)
  let T := fun a => (t.val.2.2 a).biUnion (C a)
  have ht (a : σ) : (T a).card ≤ D := by
    refine (Finset.card_biUnion_le_card_mul (t.val.2.2 a) (C a) 1 (fun b _ => P.candidates_le hv _ a b)).trans ?_
    rw [mul_one]
    exact t.property a
  refine ⟨S.biUnion T, (Finset.card_biUnion_le_card_mul S T D (fun a _ => ht a)).trans
    (Nat.mul_le_mul_right _ hs), ?_, ?_⟩
  · intro u hu
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, _, rfl⟩ := P.mem_candidates.mp hb
    exact P.cost a b j
  · intro w hw j hz
    let a := A.evalFrom t.val.1 w
    let b := A.evalFrom t.val.2.1 w
    have hab : a ≠ b := hw.1
    have h₁ : A.evalFrom (P.code a) v = z t.val.1 := by
      rw [← P.first a b hab j]
      simpa only [transition, branch, DFA.evalFrom_of_append, a, b] using congrFun hz t.val.1
    have h₂ : A.evalFrom b (P.command a b j ++ v) = z t.val.2.1 := by
      simpa only [transition, branch, DFA.evalFrom_of_append, a, b] using congrFun hz t.val.2.1
    exact Finset.mem_biUnion.mpr ⟨a, hpre a h₁, Finset.mem_biUnion.mpr
      ⟨b, hw.2, P.mem_candidates.mpr ⟨j, ⟨hab, h₂⟩, rfl⟩⟩⟩

/-- B6.2.7. The reverse counting criterion at every prescribed suffix. -/
theorem reverse (D : ℕ) :
    (P.branch D).ReverseBound (transition A) J (K * D) := by
  intro t z v hv
  obtain ⟨U, hU, hlen, hmem⟩ := P.compatible t z v hv
  refine ⟨U, hU, hlen, ?_⟩
  intro w
  have hpos : 0 ≤ ∑ u ∈ U, flag (transition A (w ++ u ++ v) = z) :=
    Finset.sum_nonneg (fun _ _ => flag_nonneg _)
  change flag (pairBad A t w) * _ ≤ _
  by_cases hb : pairBad A t w
  · rw [flag_of_true hb, one_mul]
    let steps := (P.branch D).step t w
    let wins := fun j => transition A (w ++ steps j ++ v) = z
    change (∑ j, flag (wins j)) ≤ _
    by_cases hex : ∃ j, wins j
    · obtain ⟨j, hj⟩ := hex
      have hu : steps j ∈ U := hmem w hb j hj
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun u => flag (transition A (w ++ u ++ v) = z))
        (fun _ _ => flag_nonneg _) hu)
      rw [Finset.sum_eq_single j]
      · intro i _ hij
        apply flag_of_false
        intro hi
        apply hij
        apply P.second _ _ hb.1 v hv
        have he := congrFun (Eq.trans hi (Eq.symm hj)) t.val.2.1
        simpa only [transition, steps, branch, DFA.evalFrom_of_append] using he
      · simp
    · rw [Finset.sum_eq_zero (fun j _ => flag_of_false
        (show ¬wins j from fun hj => hex ⟨j, hj⟩))]
      exact hpos
  · rw [flag_of_false hb, zero_mul]
    exact hpos

end PairRoutes

end Cerny
