module

public import Cerny.SelectorDouble

/-!
# Case B, Part 3.2. Extending a protected fan by one branch

The doubled test finds a continuation with a new branch at some common
first output. It works starting from any nonempty fan, so maximizing
over prior fans is unnecessary.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} (A : DFA α σ)

/-- No merger of the ordered pair is possible through J. -/
def Separated (x y : σ) (J : ℕ) : Prop :=
  ∀ w : List α, w.length ≤ J → A.evalFrom x w ≠ A.evalFrom y w

structure FanSlice (x y : σ) (L J : ℕ) (t : σ) (S : Finset σ) : Prop where
  nonempty : S.Nonempty
  protect : A.Protected S (J - L)
  reach : ∀ z ∈ S, ∃ w : List α, w.length ≤ L ∧ A.evalFrom x w = t ∧ A.evalFrom y w = z

variable {A} {x y z t : σ} {J L M : ℕ} {S : Finset σ}

theorem Separated.mono (h : A.Separated x y J) (hle : L ≤ J) : A.Separated x y L :=
  fun w hw => h w (hw.trans hle)

theorem Separated.transport (h : A.Separated x y J) {w : List α} (hw : w.length + L ≤ J) :
    A.Separated (A.evalFrom x w) (A.evalFrom y w) L := by
  intro v hv he
  apply h (w ++ v) (by rw [List.length_append]; omega)
  simp only [evalFrom_of_append, he]

theorem FanSlice.separated (h : A.FanSlice x y L J t S)
    (hf : A.Separated x y J) (hl : L ≤ J) (hz : z ∈ S) :
    A.Separated t z (J - L) := by
  obtain ⟨w, hw, rfl, rfl⟩ := h.reach z hz
  exact hf.transport (w := w) (by omega)

variable [DecidableEq σ]

theorem FanSlice.protect_all (h : A.FanSlice x y L J t S)
    (hf : A.Separated x y J) (hl : L ≤ J) :
    A.Protected (insert t S) (J - L) := by
  apply h.protect.insert_private (Finset.subset_insert _ _)
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  intro w hw z hz he
  rcases Finset.mem_insert.mp hz with hzt | hzS
  · exact hzt
  exact (h.separated hf hl hzS w hw he.symm).elim

theorem FanSlice.reach_act (h : A.FanSlice x y L J t S) {v : List α}
    (hv : L + v.length ≤ M) (hz : z ∈ A.act S v) :
    ∃ w : List α, w.length ≤ M ∧ A.evalFrom x w = A.evalFrom t v ∧ A.evalFrom y w = z := by
  obtain ⟨a, ha, rfl⟩ := A.mem_act.mp hz
  obtain ⟨u, hu, h₁, h₂⟩ := h.reach a ha
  exact ⟨u ++ v, by rw [List.length_append]; omega,
    by rw [evalFrom_of_append, h₁], by rw [evalFrom_of_append, h₂]⟩

theorem Protected.hit_formula (h : A.Protected S L) {v : List α}
    (hv : v.length ≤ L) (p : σ) :
    (∑ a ∈ S, if A.evalFrom a v = p then (1 : ℝ) else 0) =
      if p ∈ A.act S v then 1 else 0 := by
  have he := Finset.sum_image (f := fun z => if z = p then (1 : ℝ) else 0) (h v hv)
  rw [← he]
  simp [act]

variable [Fintype σ] {B : ℕ} {b : List α} {p : σ}

theorem FanSlice.extend (h : A.FanSlice x y L J t S) (hf : A.Separated x y J)
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (hp : A.Private (A.fullImage b) p B)
    (hb : J ≤ B) (hl : L + (2 * Fintype.card σ + b.length) ≤ M) (hm : M ≤ J) :
    ∃ t' S', A.FanSlice x y M J t' S' ∧ S'.card = S.card + 1 := by
  classical
  let D := Finset.univ.filter fun z => ∃ w : List α, w.length ≤ M ∧
    A.evalFrom x w = z ∧ A.evalFrom y w = p
  have hD : p ∉ D := by
    intro hd
    obtain ⟨_, w, hw, h₁, h₂⟩ := Finset.mem_filter.mp hd
    exact hf w (hw.trans hm) (h₁.trans h₂.symm)
  obtain ⟨v, hv, hdiff⟩ := exists_failed_double_test hc hs hp.1 hD h.nonempty t
  let u := v ++ b
  have hu : L + u.length ≤ M := by unfold u; rw [List.length_append]; omega
  have hlen : u.length ≤ J - L := by omega
  rw [h.protect.hit_formula hlen] at hdiff
  have hmiss : p ∉ A.act S u := by
    intro hh
    have hd : A.evalFrom t u ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.reach_act hu hh⟩
    exact hdiff (by rw [ite_eq_left hh, ite_eq_left hd])
  have hmem : A.evalFrom t u ∈ D := by
    by_contra hn
    exact hdiff (by rw [ite_eq_right hmiss, ite_eq_right hn])
  have hsub : A.act S u ⊆ A.fullImage b :=
    (A.act_subset_fullImage S u).trans (A.fullImage_append_subset v b)
  have hprot : A.Protected (A.act S u) (J - M) :=
    h.protect.transport (by omega)
  refine ⟨A.evalFrom t u, insert p (A.act S u), ⟨Finset.insert_nonempty _ _,
    hprot.insert_private hsub (hp.mono (by omega)), ?_⟩, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with hzp | hz'
    · subst z
      exact (Finset.mem_filter.mp hmem).2
    exact h.reach_act hu hz'
  rw [Finset.card_insert_of_notMem hmiss, (A.card_act_eq_iff S u).mpr (h.protect u hlen)]

end DFA
