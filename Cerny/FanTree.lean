module

public import Cerny.FanDetect

/-!
# Case B, Part 5.7. Counting misses

An induction on unused cell capacity bounds the law of missed cells
directly. The chosen packet at one node is the same for every test cell
at that node. Hence each branch costs at most the packet size.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} [Fintype σ] {A : DFA α σ}
    {a b x : σ} {t H m k : ℕ} {δ : ℝ}

/-- A geometric recursion for the maximum number of packet choices. -/
def branches (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 1 + m * branches m j

theorem branches_le (m j : ℕ) : branches m j ≤ (m + 1) ^ j := by
  induction j with
  | zero => simp [branches]
  | succ j ih =>
    rw [branches, pow_succ', add_mul, one_mul, Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)))

variable [DecidableEq σ] {D : ℕ} {p : FiniteLaw (Boxes A D)}
    {M : ℝ}

def treeEvent (A : DFA α σ) (a b : σ) (t H m : ℕ) (x : σ) (U : Finset σ)
    (j : ℕ) (C : Boxes A D) : Prop :=
  U ⊆ C.body ∧ C.body.card < U.card + j ∧ Miss A a b t H m x C.body

/-- B5.7.4. Count cells consistent with a partially revealed branch. -/
theorem tree_bound (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (h : ∀ S, Packet A a b t H m x S →
      M * p.prob (fun C => x ∈ pred A a b t C.body ∧ ¬Hits S C.body) ≤ δ)
    (U : Finset σ) (j : ℕ) :
    M * p.prob (treeEvent A a b t H m x U j) ≤ (branches m j : ℝ) * δ := by
  have hnone (U : Finset σ) (j : ℕ)
      (hn : ¬∃ C : Boxes A D, treeEvent A a b t H m x U j C) :
      M * p.prob (treeEvent A a b t H m x U j) ≤ (branches m j : ℝ) * δ := by
    have hz := p.mean_le (f := fun C => flag (treeEvent A a b t H m x U j C))
      (a := 0) (fun C => (flag_of_false (fun he => hn ⟨C, he⟩)).le)
    exact (mul_nonpos_of_nonneg_of_nonpos hm hz).trans (by positivity)
  induction j generalizing U with
  | zero =>
    apply hnone
    rintro ⟨C, hs, hc, _⟩
    exact hc.not_ge (by simpa using Finset.card_le_card hs)
  | succ j ih =>
    by_cases he : ∃ C : Boxes A D, treeEvent A a b t H m x U (j + 1) C
    case neg => exact hnone _ _ he
    obtain ⟨C₀, hu₀, _, _, S, hs, hn⟩ := he
    let E (C : Boxes A D) := x ∈ pred A a b t C.body ∧ ¬Hits S C.body
    let F (y : σ) := treeEvent (D := D) A a b t H m x (insert y U) j
    have hsub (C : Boxes A D) (hc : treeEvent A a b t H m x U (j+1) C) :
        E C ∨ ∃ y ∈ S, F y C := by
      obtain ⟨hu, hcard, hm'⟩ := hc
      by_cases hh : Hits S C.body
      · obtain ⟨y, hy, hy'⟩ := hh
        have hny : y ∉ U := fun h => hn ⟨y, hu₀ h, hy'⟩
        exact .inr ⟨y, hy', Finset.insert_subset_iff.mpr ⟨hy, hu⟩,
          by rw [Finset.card_insert_of_notMem hny]; omega, hm'⟩
      · exact .inl ⟨hm'.1, hh⟩
    have hu := (p.prob_mono hsub).trans ((p.prob_or_le _ _).trans
      (add_le_add le_rfl (p.prob_exists_le_sum S F)))
    refine (mul_le_mul_of_nonneg_left hu hm).trans ?_
    rw [mul_add, Finset.mul_sum, branches]
    refine (add_le_add (h S hs)
      (Finset.sum_le_sum (s := S) (fun y _ => ih (insert y U)))).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hs.size]
    push_cast
    ring

/-- B5.7.5. All eligible misses at a fixed root have small total weight. -/
theorem miss_bound (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (h : ∀ S, Packet A a b t H m x S →
      M * p.prob (fun C => x ∈ pred A a b t C.body ∧ ¬Hits S C.body) ≤ δ)
    (k : ℕ) :
    M * p.prob (fun C => C.body.card ≤ k ∧ Miss A a b t H m x C.body) ≤
      (branches m (k + 1) : ℝ) * δ := by
  refine le_trans (mul_le_mul_of_nonneg_left (p.prob_mono ?_) hm)
    (tree_bound hm hd h ∅ (k + 1))
  rintro C ⟨hc, he⟩
  exact ⟨Finset.empty_subset _, by simp [hc], he⟩

end Cerny.Fan
