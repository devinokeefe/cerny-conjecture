module

public import Cerny.ChartHit

/-!
# Case B, Part 6.1. Amplifying the insertion suffix

The prefix images only need a lower rank bound through T. An initially
protected dense set supplies that bound. The same insertion estimate
then gives an independent mixer of any prescribed positive number of
blocks, with a deterministic length cap.
-/

@[expose] public section

noncomputable section

namespace Cerny

variable {α : Type*} {σ : Type*} [Fintype σ]
  {n T L : ℕ} {δ ε : ℝ}

/-- An available finite mixing law of cost at most T and ℓ¹ diameter ε. -/
def HasMixer (A : DFA α σ) (T : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (W : Ω → List α),
    (∀ i, (W i).length ≤ T) ∧ Mixer A d W ε

namespace HasMixer

variable {A : DFA α σ}

theorem mono {T' : ℕ} {ε' : ℝ} (h : HasMixer A T ε) (ht : T ≤ T') (he : ε ≤ ε') :
    HasMixer A T' ε' := by
  obtain ⟨Ω, hΩ, d, W, hl, hm⟩ := h
  exact ⟨Ω, hΩ, d, W, fun i => (hl i).trans ht, hm.mono he⟩

theorem prod (h : HasMixer A T ε) (h' : HasMixer A L δ) :
    HasMixer A (T + L) (ε * δ) := by
  obtain ⟨Ω, hΩ, d, W, hw, hm⟩ := h
  obtain ⟨Λ, hΛ, e, V, hv, hn⟩ := h'
  refine ⟨Ω × Λ, inferInstance, d.prod e, fun i => W i.1 ++ V i.2, ?_, hm.prod hn⟩
  intro i
  rw [List.length_append]
  exact Nat.add_le_add (hw _) (hv _)

theorem pow (h : HasMixer A T ε) {k : ℕ} (hk : 1 ≤ k) : HasMixer A (k * T) (ε ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.prod h

end HasMixer

variable {A : DFA α (Fin n)}

theorem WholeInsertion.hasMixer (h : WholeInsertion A T L ε) (hc : A.StronglyConnected)
    (hn : n ≤ L) (hδ : 0 < δ) {R : Finset (Fin n)}
    (hp : A.Protected R T) (hd : δ * n ≤ (R.card : ℝ)) :
    HasMixer A T (2 * ε / δ) := by
  obtain ⟨Ξ, hΞ, p, H, Ω, hΩ, d, G, hlen, hins⟩ := h
  obtain ⟨i⟩ := p.exists_sample
  obtain ⟨j⟩ := d.exists_sample
  have hg (b : Ω) : (G b).length ≤ T := by have := hlen i b; omega
  have hh (a : Ξ) : (H a).length ≤ T := by have := hlen a j; omega
  refine ⟨Ω, hΩ, d, G, hg, mixer_of_insertion p H d G hc
    (by rwa [Fintype.card_fin]) hδ ?_ hins⟩
  intro a
  rw [Fintype.card_fin]
  apply hd.trans
  exact Nat.cast_le.mpr (((A.card_act_eq_iff R _).mpr (hp (H a) (hh a))).symm.trans_le
    (Finset.card_le_card (A.act_subset_fullImage R (H a))))

end Cerny
