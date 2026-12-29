module

public import Cerny.CodeRows

/-!
# Case B, §8.1. One common optimal mask

A whole extra time block is reserved for the suffix. This selection uses only
the integer range of the score. No enumeration of histories is needed.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

/-- B8.1.6. A score in {0,…,H} cannot increase H+1 times. -/
theorem score_plateau {ι : Type*} (valid : ℕ → ι → Prop) (cost : ι → ℝ)
    (H : ℕ) (hinit : ∃ x, valid 0 x)
    (hcost : ∀ j, j ≤ H + 1 → ∀ x, valid j x → ∃ k : ℕ, k ≤ H ∧ cost x = (k : ℝ)) :
    ∃ j ≤ H, ∃ x, valid j x ∧ ∀ y, valid (j+1) y → cost y ≤ cost x := by
  by_contra hn
  have hg (j : ℕ) (hj : j ≤ H + 1) :
      ∃ x, valid j x ∧ (j : ℝ) ≤ cost x := by
    induction j with
    | zero =>
      obtain ⟨x, hx⟩ := hinit
      obtain ⟨k, _, hk⟩ := hcost _ hj x hx
      exact ⟨x, hx, by simp [hk]⟩
    | succ j ih =>
      obtain ⟨x, hx, hlo⟩ := ih (by omega)
      have hex : ∃ y, valid (j+1) y ∧ cost x < cost y := by
        by_contra hne
        exact hn ⟨j, by omega, x, hx, fun y hy => le_of_not_gt fun hxy => hne ⟨y, hy, hxy⟩⟩
      obtain ⟨y, hy, hxy⟩ := hex
      obtain ⟨k, _, hk⟩ := hcost _ hj y hy
      have hlt : (j : ℝ) < (k : ℝ) := (hlo.trans_lt hxy).trans_eq hk
      have hjk : j < k := by exact_mod_cast hlt
      exact ⟨y, hy, by rw [hk]; exact_mod_cast Nat.succ_le_of_lt hjk⟩
  obtain ⟨x, hx, hlo⟩ := hg (H+1) le_rfl
  obtain ⟨k, hk, heq⟩ := hcost _ le_rfl x hx
  rw [heq] at hlo
  have : H + 1 ≤ k := by exact_mod_cast hlo
  omega

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {X : Finset σ} {r S : σ → ℝ} {t L : ℕ}

/-- A row with a witness history from r and with support in X. -/
structure History (A : DFA α σ) (r : σ → ℝ) (X : Finset σ) (t : ℕ) (S : σ → ℝ) : Prop where
  witness : ∃ w : List α, w.length ≤ t ∧ A.pushRow w r = S
  support : rowSupport S ⊆ X

theorem History.mono (h : History A r X t S) (ht : t ≤ L) : History A r X L S := by
  obtain ⟨w, hw, he⟩ := h.witness
  exact ⟨⟨w, hw.trans ht, he⟩, h.support⟩

theorem History.sum (h : History A r X t S) : (∑ x, S x) = ∑ x, r x := by
  obtain ⟨w, _, rfl⟩ := h.witness
  exact A.pushRow_sum w r

theorem pushRow_support (w : List α) (h : rowSupport S ⊆ X) :
    rowSupport (A.pushRow w S) ⊆ A.act X w := by
  apply support_subset_iff.mpr
  intro y hy
  rw [DFA.pushRow_apply]
  apply Finset.sum_eq_zero
  intro x _
  split
  · rename_i hxy
    exact support_subset_iff.mp h x (fun hx => hy (A.mem_act.mpr ⟨x, hx, hxy⟩))
  · rfl

theorem History.append (h : History A r X t S) (w : List α) (hw : t + w.length ≤ L)
    (hX : A.act X w ⊆ X) : History A r X L (A.pushRow w S) := by
  obtain ⟨z, hz, he⟩ := h.witness
  refine ⟨⟨z ++ w, ?_, by rw [DFA.pushRow_append, he]⟩, ?_⟩
  · rw [List.length_append]
    omega
  · exact (pushRow_support w h.support).trans hX

/-- B8.1.7. The maximal score is attained with a full L letters left for the
random return, the fixed intermediate word, and each shifted suffix. -/
theorem exists_maximal_history (c : (σ → ℝ) → σ → ℝ)
    {M T : ℕ} (hinit : ∃ S, History A r X L S)
    (hbudget : (M^2 + 2) * L ≤ T)
    (hc : ∀ S, History A r X T S → IntegralRow (c S) ∧ massAbs (c S) ≤ (M : ℝ)) :
    ∃ S, History A r X T S ∧
      ∀ w : List α, w.length ≤ L → A.act X w ⊆ X →
        History A r X T (A.pushRow w S) ∧ score (c (A.pushRow w S)) ≤ score (c S) := by
  let valid := fun j S => History A r X ((j+1)*L) S
  have hfirst : ∃ S, valid 0 S := by simpa only [valid, zero_add, one_mul] using hinit
  have hfit (j : ℕ) (hj : j ≤ M^2 + 1) :
      (j+1)*L ≤ T := (Nat.mul_le_mul_right L (by omega : j+1 ≤ M^2+2)).trans hbudget
  have hs (j : ℕ) (hj : j ≤ M^2 + 1) (S : σ → ℝ) (hS : valid j S) :
      ∃ k : ℕ, k ≤ M^2 ∧ score (c S) = (k : ℝ) := by
    obtain ⟨hit, hm⟩ := hc S (hS.mono (hfit j hj))
    exact hit.score_nat hm
  obtain ⟨j, hj, S, hS, hmax⟩ := score_plateau valid (fun S => score (c S)) (M^2) hfirst hs
  refine ⟨S, hS.mono (hfit j (by omega)), ?_⟩
  intro w hw hX
  have hnext : valid (j+1) (A.pushRow w S) := by
    apply hS.append w _ hX
    rw [Nat.add_mul (j+1) 1 L, one_mul]
    omega
  exact ⟨hnext.mono (hfit _ (by omega)), hmax _ hnext⟩

end Cerny
