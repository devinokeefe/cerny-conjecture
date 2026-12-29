module

public import Cerny.RecordsIteration
public import Cerny.RecordsProfile

/-!
# Case B, Part 6.3. One small rank drop on a finite grid

If a δ fraction of the states are protected, any increasing list of
at least 128/δ successive intervals in the protected budget contains a
drop small enough for Part 1.5. The number of intervals is independent
of the automaton size. No preliminary approximation to an integer ratio
is needed.
-/

@[expose] public section

namespace DFA

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {T : ℕ} {R : Finset σ}

theorem Protected.le_rankR (h : A.Protected R T) {s : ℕ} (hs : s ≤ T) :
    (R.card : ℝ) ≤ A.rankR s := by
  obtain ⟨w, hw, he⟩ := A.exists_minRank s
  rw [rankR, ← he]
  exact Nat.cast_le.mpr (((A.card_act_eq_iff R _).mpr (h w (hw.trans hs))).symm.trans_le
    (Finset.card_le_card (A.act_subset_fullImage R w)))

theorem Protected.exists_small_drop {K : ℕ} {δ : ℝ} (h : A.Protected R T)
    (hd : δ * Fintype.card σ ≤ (R.card : ℝ)) (hk : 128 ≤ (K : ℝ) * δ)
    (t : ℕ → ℕ) (ht : ∀ i, i ≤ K → t i ≤ T) :
    ∃ i : ℕ, i < K ∧
      64 * (A.rankR (t i) - A.rankR (t (i + 1))) ≤ A.rankR (t (i + 1)) / 2 := by
  by_contra! hn
  have hsum (j : ℕ) (hj : j ≤ K) :
      j * (δ * Fintype.card σ) + 128 * A.rankR (t j) ≤ 128 * A.rankR (t 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hd' := hd.trans (h.le_rankR (ht (j + 1) hj))
      rw [Nat.cast_succ]
      linarith only [ih (Nat.le_of_succ_le hj), hd', hn j hj]
  have hfloor := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (Fintype.card σ))
  linarith only [hsum K le_rfl, hfloor, A.rankR_le_card (t 0), A.rankR_pos (t K)]

end DFA

namespace Cerny.Chart

variable {α : Type*} {n : ℕ} {A : DFA α (Fin n)}

def grid (p Δ : ℝ) (i : ℕ) : ℝ := p + ((i : ℝ) + 1) * Δ

theorem grid_step (p Δ : ℝ) (i : ℕ) : grid p Δ (i + 1) = grid p Δ i + Δ := by
  unfold grid
  push_cast
  ring

theorem grid_mono (p : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) : Monotone (grid p Δ) := by
  intro i j hij
  unfold grid
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr hij) le_rfl) hΔ)

theorem exists_grid_drop {K : ℕ} {p Δ δ : ℝ} {R : Finset (Fin n)}
    (hd : δ * n ≤ (R.card : ℝ)) (hk : 128 ≤ (K : ℝ) * δ) (hΔ : 0 ≤ Δ)
    (hp : A.Protected R (powerBudget n (grid p Δ K))) :
    ∃ i : ℕ, i < K ∧
      64 * (A.rankR (powerBudget n (grid p Δ i)) -
        A.rankR (powerBudget n (grid p Δ i + Δ))) ≤
        A.rankR (powerBudget n (grid p Δ i + Δ)) / 2 := by
  have hn : (1 : ℝ) ≤ n := by
    have h := A.card_pos
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  obtain ⟨i, hi, he⟩ := hp.exists_small_drop (by rwa [Fintype.card_fin]) hk
    (fun j => powerBudget n (grid p Δ j)) (fun _ hj =>
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn (grid_mono p hΔ hj)))
  rw [grid_step] at he
  exact ⟨i, hi, he⟩

end Cerny.Chart
