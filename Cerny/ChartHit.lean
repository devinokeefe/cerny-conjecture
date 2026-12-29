module

public import Cerny.ChartInsertion
public import Cerny.RecordsLength

/-!
# Case B, Part 6.1. A mixing suffix from insertion

A state present in a large fraction of prefix images permits comparison
of two output laws by evaluating both maps at an input reaching that
state. Short routes transport this bound to all pairs of states.
-/

@[expose] public section

noncomputable section

namespace Cerny

variable {α σ τ Ω Ξ : Type*} [Fintype σ] [Fintype τ] [Fintype Ω] [Fintype Ξ]

theorem FiniteLaw.transport_transport (d : FiniteLaw Ω) (f : Ω → σ) (g : σ → τ) :
    (d.transport f).transport g = d.transport (fun i => g (f i)) := by
  apply FiniteLaw.eq_of_wt_eq
  funext x
  rw [FiniteLaw.wt_transport, FiniteLaw.mean_transport, FiniteLaw.wt_transport]

variable [DecidableEq σ] {A : DFA α σ} {δ ε : ℝ}

theorem output_lone_le_insertionDistance (d : FiniteLaw Ω) (G : Ω → List α)
    {x : σ} {h : List α} (hx : x ∈ A.fullImage h) (u : List α) :
    (outputLaw A d G x).lone (outputLaw A d G (A.evalFrom x u)) ≤
      insertionDistance A d G h u := by
  obtain ⟨y, rfl⟩ := A.mem_fullImage.mp hx
  have he := (mapOutput A d G h).lone_transport (mapOutput A d G (h ++ u))
    (fun f => f y)
  rw [insertion_eq_lone]
  simpa only [outputLaw, mapOutput, FiniteLaw.transport_transport,
    DFA.evalFrom_of_append] using he

theorem exists_frequent_state (p : FiniteLaw Ξ) (H : Ξ → List α)
    (hd : ∀ i, δ * Fintype.card σ ≤ (A.rank (H i) : ℝ)) :
    ∃ x : σ, δ ≤ p.prob (fun i => x ∈ A.fullImage (H i)) := by
  let f (x : σ) := p.prob (fun i => x ∈ A.fullImage (H i))
  have he (i : Ξ) : ∑ x, flag (x ∈ A.fullImage (H i)) = (A.rank (H i) : ℝ) := by
    simp [flag, DFA.rank]
    rfl
  have hsum : δ * Fintype.card σ ≤ ∑ x, f x := by
    have hm := p.le_mean hd
    simp_rw [← he, p.mean_sum] at hm
    exact hm
  obtain ⟨x, _, hx⟩ := Finset.univ.exists_max_image f ⟨A.start, Finset.mem_univ _⟩
  have hle := hsum.trans (Finset.sum_le_sum hx)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hle
  exact ⟨x, le_of_mul_le_mul_left hle (Nat.cast_pos.mpr A.card_pos)⟩

theorem mixer_of_insertion (p : FiniteLaw Ξ) (H : Ξ → List α)
    (d : FiniteLaw Ω) (G : Ω → List α) {L : ℕ}
    (hc : A.StronglyConnected) (hn : Fintype.card σ ≤ L) (hδ : 0 < δ)
    (hd : ∀ i, δ * Fintype.card σ ≤ (A.rank (H i) : ℝ))
    (hins : ∀ u : List α, u.length ≤ L →
      p.mean (fun i => insertionDistance A d G (H i) u) ≤ ε) :
    Mixer A d G (2 * ε / δ) := by
  obtain ⟨x, hx⟩ := exists_frequent_state p H hd
  have hrow (y : σ) : (outputLaw A d G x).lone (outputLaw A d G y) ≤ ε / δ := by
    obtain ⟨u, hu, hlen⟩ := hc.short_route x y
    let r := (outputLaw A d G x).lone (outputLaw A d G y)
    have hr : 0 ≤ r := FiniteLaw.lone_nonneg _ _
    have hl (i : Ξ) : flag (x ∈ A.fullImage (H i)) * r ≤
        insertionDistance A d G (H i) u := by
      by_cases hi : x ∈ A.fullImage (H i)
      · rw [flag_of_true hi, one_mul]
        simpa only [r, hu] using output_lone_le_insertionDistance d G hi u
      rw [flag_of_false hi, zero_mul]
      exact insertionDistance_nonneg _ _ _ _ _
    have hm := (p.mean_mono hl).trans (hins u (hlen.trans ((Nat.sub_le _ _).trans hn)))
    rw [FiniteLaw.mean_mul] at hm
    exact (le_div_iff₀' hδ).mpr ((mul_le_mul_of_nonneg_right hx hr).trans hm)
  intro y z
  apply (FiniteLaw.lone_triangle _ (outputLaw A d G x) _).trans
  rw [FiniteLaw.lone_comm (outputLaw A d G y), two_mul, add_div]
  exact add_le_add (hrow y) (hrow z)

end Cerny
