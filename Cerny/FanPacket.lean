module

public import Cerny.FanAnchors
public import Cerny.FanCompress

/-!
# Case B, Parts 5.4 and 5.5. Packets and compression at arbitrary roots

The anchor supplies a protected set at every root and a compression
command at every root. The latter is applied to a larger star than
the one required for packet membership.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} [Fintype σ] {A : DFA α σ} {a b x y : σ}
    {B T t t' H H' m n u d : ℕ} {S : Finset σ}

/-- A simultaneous protected subset of one directed star. -/
structure Packet (A : DFA α σ) (a b : σ) (t H m : ℕ) (x : σ)
    (S : Finset σ) : Prop where
  targets : S ⊆ star A a b t x
  size : S.card = m
  safe : A.Protected S H

theorem Packet.mono (h : Packet A a b t H m x S) (ht : t ≤ t') (hh : H' ≤ H) :
    Packet A a b t' H' m x S :=
  ⟨h.targets.trans (star_mono ht), h.size, h.safe.mono hh⟩

/-- A reverse packet at y presenting the edge back to x. -/
def Reciprocal (A : DFA α σ) (a b : σ) (t H n : ℕ) (x y : σ) : Prop :=
  ∃ S, Packet A b a t H n y S ∧ x ∈ S

theorem Reciprocal.mono (h : Reciprocal A a b t H n x y)
    (ht : t ≤ t') (hh : H' ≤ H) : Reciprocal A a b t' H' n x y := by
  obtain ⟨S, hs, hx⟩ := h
  exact ⟨S, hs.mono ht hh, hx⟩

variable [DecidableEq σ]

/-- B5.5.1. Packets and their reverse presentations can be moved by
every common continuation within both budgets. -/
theorem Packet.move (h : Packet A a b t H m x S) {v : List α}
    (ht : t + v.length ≤ t') (hh : v.length + H' ≤ H) :
    Packet A a b t' H' m (A.evalFrom x v) (A.act S v) := by
  refine ⟨?_, ((A.card_act_eq_iff _ _).mpr (h.safe v (by omega))).trans h.size,
    h.safe.transport hh⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := A.mem_act.mp hz
  exact star_append (h.targets hy) ht

theorem Reciprocal.move (h : Reciprocal A a b t H n x y) {v : List α}
    (ht : t + v.length ≤ t') (hh : v.length + H' ≤ H) :
    Reciprocal A a b t' H' n (A.evalFrom x v) (A.evalFrom y v) := by
  obtain ⟨S, hs, hx⟩ := h
  exact ⟨_, hs.move ht hh, A.mem_act.mpr ⟨x, hx, rfl⟩⟩

/-- A supply of packets, with matching upper bounds on compressed stars. -/
structure Supply (A : DFA α σ) (a b : σ) (t H u m : ℕ) : Prop where
  packets : ∀ x, ∃ S, Packet A a b (t + u) (2 * H) m x S
  compress : ∀ x, ∃ v : List α, v.length ≤ u ∧
    (A.act (star A a b (t + 3 * H) x) v).card ≤ m

/-- B5.4.6. Transport from and to a single stable anchor. -/
theorem Stable.supply (h : Stable A a b x t (4 * H) d)
    (hc : A.StronglyConnected) (hra : Raising A B T)
    (hu : Fintype.card σ + d ^ 2 * B ≤ u) (hh : u ≤ H)
    (ht : 3 * H + d ^ 2 * B ≤ T) :
    ∃ m, 0 < m ∧ m ≤ d ∧ Supply A a b t H u m := by
  obtain ⟨v, hv, hp⟩ := hra.compress h.small ht
  let S := A.act (star A a b t x) v
  have hn : S.Nonempty := by
    obtain ⟨z, hz⟩ := h.nonempty
    exact ⟨_, A.mem_act.mpr ⟨z, hz, rfl⟩⟩
  have hS : Packet A a b (t + v.length) (3 * H) S.card (A.evalFrom x v) S := by
    refine ⟨?_, rfl, hp⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := A.mem_act.mp hz
    exact star_append hy le_rfl
  refine ⟨S.card, Finset.card_pos.mpr hn, (A.card_act_le _ _).trans h.small, ?_, ?_⟩
  · intro y
    obtain ⟨w, he, hw⟩ := hc.short_route (A.evalFrom x v) y
    rw [← he]
    exact ⟨_, hS.move (by omega) (by omega)⟩
  · intro y
    obtain ⟨w, he, hw⟩ := hc.short_route y x
    refine ⟨w ++ v, by rw [List.length_append]; omega, ?_⟩
    rw [DFA.act_append]
    apply Finset.card_le_card
    apply A.act_mono
    intro z hz
    obtain ⟨e, he', rfl⟩ := A.mem_act.mp hz
    have hmem := star_append he'
      (by omega : t + 3 * H + w.length ≤ t + 4 * H)
    rwa [he, h.same] at hmem

/-- B5.4.7. The entire predecessor set of a cell has a common
compression command. -/
theorem Supply.pred_card (h : Supply A b a t H u n)
    {C : Finset σ} (hc : Cell A H' C) (hh : H' ≤ H) :
    ∃ v : List α, v.length ≤ H' + u ∧
      (A.act (pred A a b (t + 2 * H) C) v).card ≤ n := by
  obtain ⟨v, hv, z, hz⟩ := hc
  obtain ⟨w, hw, hs⟩ := h.compress z
  refine ⟨v ++ w, by rw [List.length_append]; omega, ?_⟩
  rw [DFA.act_append]
  refine le_trans (Finset.card_le_card (A.act_mono ?_ _)) hs
  intro y hy
  obtain ⟨x, hx, rfl⟩ := A.mem_act.mp hy
  exact pred_to_star (by omega : t + 2 * H + v.length ≤ t + 3 * H) hz hx

/-- B5.5.2. The output of every additional source lies in the
image of the saturated reverse packet. -/
theorem Supply.activate (h : Supply A b a t H u n) (hu : u ≤ H)
    (hy : y ∈ star A a b (t + 2 * H) x) :
    ∃ v : List α, v.length ≤ u ∧
      Reciprocal A a b (t + u + v.length) (2 * H - v.length) n
        (A.evalFrom x v) (A.evalFrom y v) := by
  obtain ⟨S, hs⟩ := h.packets y
  obtain ⟨v, hv, hv'⟩ := h.compress y
  have hp := hs.move (v := v) le_rfl
    (by omega : v.length + (2 * H - v.length) ≤ 2 * H)
  refine ⟨v, hv, _, hp, ?_⟩
  have hsub : S ⊆ star A b a (t + 3 * H) y :=
    hs.targets.trans (star_mono (by omega))
  have he := Finset.eq_of_subset_of_card_le (A.act_mono hsub v)
    (hv'.trans_eq hp.size.symm)
  rw [he]
  exact A.mem_act.mpr ⟨x, star_mono (by omega : t + 2 * H ≤ t + 3 * H)
    (star_swap.mp hy), rfl⟩

end Cerny.Fan
