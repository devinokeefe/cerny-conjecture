module

public import Cerny.FanPresentation

/-!
# Case B, Part 5.7. Detecting misses at good roots

Start with a single safe label in the cell. Each doubled test either
gives the required miss or adds a new label to the subset already
reached. Thus the test consumes at most two packet transitions per
new label. No connected-component choices are needed.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} [Fintype σ] {A : DFA α σ} {a b x y : σ}
    {H t m j k : ℕ} {G : σ → Prop}

/-- A transition along any available protected packet of a given size. -/
def Step (A : DFA α σ) (a b : σ) (t H m : ℕ) (x y : σ) : Prop :=
  ∃ S, Packet A a b t H m x S ∧ y ∈ S

/-- Good at every state reachable in at most j steps, allowing either
orientation at each step. -/
def Safe (A : DFA α σ) (a b : σ) (t H m : ℕ) (G : σ → Prop) : ℕ → σ → Prop
  | 0, x => G x
  | j+1, x => G x ∧ ∀ y,
      (Step A a b t H m x y ∨ Step A b a t H m x y) → Safe A a b t H m G j y

theorem Safe.good (h : Safe A a b t H m G j x) : G x := by
  cases j with
  | zero => exact h
  | succ _ => exact h.1

theorem Safe.mono (h : Safe A a b t H m G j x) (hk : k ≤ j) :
    Safe A a b t H m G k x := by
  induction k generalizing j x with
  | zero => exact h.good
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Safe] at h ⊢
      exact ⟨h.1, fun y hy => ih (h.2 y hy) (by omega)⟩

theorem Safe.next (h : Safe A a b t H m G j x) (hk : k + 1 ≤ j)
    (he : Step A a b t H m x y ∨ Step A b a t H m x y) :
    Safe A a b t H m G k y := by
  have h' := h.mono hk
  rw [Safe] at h'
  exact h'.2 y he

/-- The root sees the cell but can choose a packet avoiding it. -/
def Miss (A : DFA α σ) (a b : σ) (t H m : ℕ) (x : σ) (C : Finset σ) : Prop :=
  x ∈ pred A a b t C ∧ ∃ S, Packet A a b t H m x S ∧ ¬Hits S C

variable [DecidableEq σ] {S C Z : Finset σ}

/-- B5.7.2. Grow a reachable subcell or certify a miss at a good root. -/
theorem Presentation.grow (p : Presentation A a b t H m m x S)
    (hf : Far A a b (t + 2 * H + H)) (hc : Cell A H C)
    (hm : 0 < m) (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (hz : Z.Nonempty) (hs : Z ⊆ C) (hk : C.card ≤ Z.card + k)
    (hgood : ∀ z ∈ Z, Safe A a b (t + 2 * H) H m G (2 * k + 1) z) :
    ∃ q, G q ∧ Miss A a b (t + 2 * H) H m q C := by
  induction k using Nat.strong_induction_on generalizing Z with
  | h k ih =>
    obtain ⟨w, hw, ⟨v, hv, he, z, hz', hvz⟩, hmiss⟩ :=
      p.distinguish hf (hc.sub hs) hz hm hconn hsync
    let q := A.evalFrom x w
    have hback : Step A b a (t + 2 * H) H m z q := by
      unfold q
      rw [← he]
      exact p.reverse v hv z hvz
    have hq := (hgood z hz').next (Nat.le_refl _) (.inr hback)
    by_cases hh : Hits (A.act S w) C
    · obtain ⟨y, hy, hwy⟩ := hh
      have hy' : y ∉ Z := fun h => hmiss ⟨y, h, hwy⟩
      have hsub := Finset.insert_subset_iff.mpr (And.intro hy hs)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hy'] at hcard
      apply ih (k-1) (by omega) (Finset.insert_nonempty y Z) hsub
        (by rw [Finset.card_insert_of_notMem hy']; omega)
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hq.next (by omega) (.inl ⟨_, p.packets w hw, hwy⟩)
      · exact (hgood u hu').mono (by omega)
    · refine ⟨q, hq.good, mem_pred.mpr ⟨z, hs hz', ?_⟩, _, p.packets w hw, hh⟩
      unfold q
      rw [← he]
      exact (p.packets v hv).targets hvz

/-- B5.7.3. A single safe member of a small cell is sufficient. -/
theorem Presentation.detect (p : Presentation A a b t H m m x S)
    (hf : Far A a b (t + 2 * H + H)) (hc : Cell A H C)
    (hm : 0 < m) (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (hk : C.card ≤ k) (hy : y ∈ C)
    (hgood : Safe A a b (t + 2 * H) H m G (2 * k) y) :
    ∃ q, G q ∧ Miss A a b (t + 2 * H) H m q C := by
  have hpos := (Finset.card_pos.mpr ⟨y, hy⟩).trans_le hk
  refine p.grow hf hc hm hconn hsync (Finset.singleton_nonempty y)
    (Finset.singleton_subset_iff.mpr hy)
    (by rw [Finset.card_singleton]; omega : C.card ≤ ({y} : Finset σ).card + (k - 1)) ?_
  intro z hz
  rw [Finset.mem_singleton.mp hz]
  exact hgood.mono (by omega)

end Cerny.Fan
