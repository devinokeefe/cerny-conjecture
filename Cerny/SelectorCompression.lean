module

public import Cerny.SelectorMark

/-!
# Case B, Part 3.3. Compression for all later tests

Run the marking step on the remaining unmarked labels at each stage.
At most D stages suffice if 2^D exceeds the input size. The proof counts
the contribution of each marked set separately, without representing
the deterministic product by an averaged row.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} [DecidableEq σ] (A : DFA α σ)

theorem hits_of_cover {U D E : Finset σ} {v : List α} (h : A.act U v ⊆ D ∪ E)
    (w t : List α) (Y : Finset σ) :
    (A.hits (A.act U (v ++ w)) t Y).card ≤
      (A.hits D (w ++ t) Y).card + (A.hits (A.act E w) t Y).card := by
  have hsub : A.hits (A.act U (v ++ w)) t Y ⊆
      A.act (A.hits D (w ++ t) Y) w ∪ A.hits (A.act E w) t Y := by
    intro x hx
    obtain ⟨hxU, hxY⟩ := A.mem_hits.mp hx
    rw [act_append] at hxU
    obtain ⟨a, ha, rfl⟩ := A.mem_act.mp hxU
    rcases Finset.mem_union.mp (h ha) with hd | he
    · exact Finset.mem_union_left _ (A.mem_act.mpr ⟨a, A.mem_hits.mpr
        ⟨hd, by rwa [evalFrom_of_append]⟩, rfl⟩)
    exact Finset.mem_union_right _ (A.mem_hits.mpr ⟨A.mem_act.mpr ⟨a, he, rfl⟩, hxY⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (A.card_act_le _ _) le_rfl))

variable [Fintype σ]

/-- A single product controls every later word t and output test Y.
The comparison hypothesis on R may depend on t and Y. -/
def Compresses (R U : Finset σ) (q : ℝ) (L D : ℕ) (w : List α) : Prop :=
  w.length ≤ D * L ∧
  ∀ (t : List α) (Y : Finset σ) (M : ℝ),
    (∀ u : List α, u.length ≤ D * L → ((A.hits R (u ++ t) Y).card : ℝ) ≤ M) →
    q * (R.card : ℝ) * (A.hits (A.act U w) t Y).card ≤ 2 * Fintype.card σ * M * D

variable {A} {R U : Finset σ} {L D : ℕ} {q : ℝ}

theorem WordComparison.exists_compression (h : A.WordComparison L q)
    (hq : 0 ≤ q) (hr : R.Nonempty) (hu : U.card < 2 ^ D) :
    ∃ w : List α, A.Compresses R U q L D w := by
  have hempty (j : ℕ) : A.Compresses R ∅ q L j [] := by
    refine ⟨Nat.zero_le _, ?_⟩
    intro t Y M hM
    have hm : 0 ≤ M := (Nat.cast_nonneg _).trans (hM [] (Nat.zero_le _))
    simp only [act_nil, hits, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  induction D generalizing U with
  | zero =>
    have hu' : U = ∅ := Finset.card_eq_zero.mp (by simpa using hu)
    subst U
    exact ⟨[], hempty 0⟩
  | succ D ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], hempty _⟩
    obtain ⟨v, F, E, hv, hcover, hsmall, hmark⟩ := h.marking hq hr hne
    rw [pow_succ'] at hu
    obtain ⟨w, hw, hcap⟩ := ih (U := E) (by omega)
    refine ⟨v ++ w, ?_, ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    intro t Y M hM
    have hleft := hmark (w ++ t) Y M (by
      intro u hu
      rw [← List.append_assoc]
      apply hM
      rw [List.length_append, Nat.succ_mul]
      omega)
    have hright := hcap t Y M (fun u hu => hM u (by rw [Nat.succ_mul]; omega))
    have hsum := mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr (A.hits_of_cover hcover w t Y))
      (mul_nonneg hq (Nat.cast_nonneg R.card))
    rw [Nat.cast_add, mul_add] at hsum
    rw [Nat.cast_succ, mul_add, mul_one, add_comm]
    exact hsum.trans (add_le_add hleft hright)

theorem StronglyConnected.exists_compression {J : ℕ} (hc : A.StronglyConnected)
    (hr : R.Nonempty) (hj : J ≤ Fintype.card σ) (hd : Fintype.card σ < 2 ^ D) :
    ∃ w : List α, w.length ≤ D * (J * Fintype.card σ) ∧
      ∀ (t : List α) (Y : Finset σ) (M : ℝ),
      (∀ u : List α, u.length ≤ D * (J * Fintype.card σ) →
        ((A.hits R (u ++ t) Y).card : ℝ) ≤ M) →
      (J : ℝ) / (2 * Fintype.card σ) * R.card * (A.hits (A.fullImage w) t Y).card ≤
        2 * Fintype.card σ * M * D :=
  (hc.short_comparison hj).exists_compression (U := Finset.univ)
    (by positivity) hr (by rwa [Finset.card_univ])

end DFA
