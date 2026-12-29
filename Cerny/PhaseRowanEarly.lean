module

public import Cerny.PhaseRowanTested
public import Cerny.PhaseRowanOrbit

/-!
# Rowan (3). A short basis forces an early mark

The basis of the rounded row is fixed before the independent draw
in the readout. Including the empty word certifies positive mass.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Finset Stat

variable {n k : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Z : Fin n → ℕ}

/-- R3.5. Correct readings on the menu force a constant reading on
the entire orbit. A reset contradicts it at any proper fibre. -/
theorem impossible_menu (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (Z : Fin n → ℕ) (hk : 1 ≤ k) :
    ∃ S : Finset (List ι), S.card ≤ n + 1 ∧ (∀ g ∈ S, g.length ≤ n) ∧
      ∀ t : List ι, 1 < A.rank t → ∀ y : Fin n,
        ∃ g ∈ S, read A (g ++ t) Z y ≠ k := by
  classical
  obtain ⟨S, hs', hlen, hmenu⟩ := orbit_readings A (castRow Z)
  refine ⟨insert [] S, (card_insert_le _ _).trans (Nat.add_le_add_right hs' _), ?_, ?_⟩
  · intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · simp
    exact hlen g hg
  intro t ht y
  by_contra! hpass
  have h₀ (g : List ι) (hg : g ∈ insert [] S) :
      A.pushRow (g ++ t) (castRow Z) y = (k : ℝ) := by
    rw [← read_eq, hpass g hg]
  have ht' := h₀ [] (mem_insert_self _ _)
  have hp : 0 < ∑ x, castRow Z x := by
    apply lt_of_lt_of_le (Nat.cast_pos.mpr hk : (0 : ℝ) < k)
    rw [← ht', A.pushRow_apply]
    apply sum_le_sum
    intro x _
    split
    · exact le_rfl
    exact Nat.cast_nonneg _
  let c := (k : ℝ) / ∑ x, castRow Z x
  have he : c * (∑ x, castRow Z x) = k := div_mul_cancel₀ _ hp.ne'
  have hfull (v : List ι) : A.pushRow (v ++ t) (castRow Z) y = (k : ℝ) := by
    apply Eq.trans _ he
    exact hmenu t y c (fun g hg => (h₀ g (mem_insert_of_mem hg)).trans he.symm) v
  have hx : ∃ x, A.evalFrom x t ≠ y := by
    by_contra! hall
    apply not_le_of_gt ht
    apply Finset.card_le_one.mpr
    intro x hx z hz
    obtain ⟨x', rfl⟩ := A.mem_fullImage.mp hx
    obtain ⟨z', rfl⟩ := A.mem_fullImage.mp hz
    rw [hall, hall]
  obtain ⟨x, hx⟩ := hx
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := hc (A.evalFrom A.start u) x
  have hconst (i : Fin n) : A.evalFrom i ((u ++ v) ++ t) ≠ y := by
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, hu i A.start, hv]
    exact hx
  have hz := hfull (u ++ v)
  simp only [A.pushRow_apply, hconst, ite_false, sum_const_zero] at hz
  exact (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne hz

namespace Readout

variable {Y V T : Finset (Fin n)} {p : Fin n → ℝ} {G : Draw ι}
    {C B K : ℕ} {w : List ι} {α b p₀ ρ R u : ℝ}
    (z : Readout A Y V p G w T C B k K α b p₀ ρ R)

include z

theorem live_rank (hα : 1 < α * n) (i : G.Ω) : 1 < A.rank (G.word i ++ w) := by
  have h := z.coverage [] (Nat.zero_le _) i
  rw [List.nil_append] at h
  have hs : live A T (G.word i ++ w) K ⊆ A.fullImage (G.word i ++ w) :=
    fun _ hx => (mem_filter.mp hx).2.1
  exact (show 1 < (live A T (G.word i ++ w) K).card by
    exact_mod_cast hα.trans_le h).trans_le (card_le_card hs)

theorem menu_fails (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hα : 1 < α * n) (Z : Fin n → ℕ) :
    ∃ S : Finset (List ι), S.card ≤ n + 1 ∧ (∀ g ∈ S, g.length ≤ n) ∧
      α * n ≤ ∑ g ∈ S, G.law.mean (fun i =>
        ∑ x ∈ T, flag (read A (g ++ G.word i ++ w) Z x ≠ k)) := by
  obtain ⟨S, hcard, hlen, he⟩ := impossible_menu hc hs Z z.count
  refine ⟨S, hcard, hlen, ?_⟩
  rw [← G.law.mean_sum S (fun g i => ∑ x ∈ T, flag (read A (g ++ G.word i ++ w) Z x ≠ k))]
  apply G.law.le_mean
  intro i
  rw [sum_comm]
  have h := z.coverage [] (Nat.zero_le _) i
  rw [List.nil_append] at h
  apply h.trans
  have hsub : live A T (G.word i ++ w) K ⊆ T := filter_subset _ T
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => sum_nonneg fun _ _ => flag_nonneg _))
  let U := live A T (G.word i ++ w) K
  rw [show (U.card : ℝ) = ∑ _x ∈ U, (1 : ℝ) by simp]
  apply sum_le_sum
  intro x _
  obtain ⟨g, hg, hn⟩ := he _ (z.live_rank hα i) x
  apply le_trans _ (single_le_sum (f := fun g => flag (read A (g ++ G.word i ++ w) Z x ≠ k))
    (fun _ _ => flag_nonneg _) hg)
  rw [List.append_assoc, flag_of_true hn]

end Readout

end Cerny.Rowan
