module

public import Cerny.RecordsStopWitness
public import Cerny.RecordsStopMatching

/-!
# Common selector. Support levels and transport of two other labels

If the root survives singly and avoids the previous level, every
support point must survive. Only two other labels are tracked.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {K s : ℕ} {r : Fin n → ℝ} {x : Fin n} {w : List ι}

def roots (A : DFA ι (Fin n)) (K : ℕ) (Y : Finset (Fin n)) (s : ℕ) :=
  possible Y (fun r => Witness A K r ∧ (rowSupport r).card ≤ s)

def eligible (A : DFA ι (Fin n)) (K : ℕ) (Y : Finset (Fin n)) (s : ℕ)
    (x : Fin n) (S : Finset (Fin n)) : Prop :=
  ∃ r, Witness A K r ∧ (rowSupport r).card ≤ s ∧ rowSupport r ⊆ Y ∧
    r x ≠ 0 ∧ S ⊆ rowSupport r

theorem roots_subset (A : DFA ι (Fin n)) (K : ℕ) (Y : Finset (Fin n)) (s : ℕ) :
    roots A K Y s ⊆ Y := possible_subset _ _

theorem support_bound (A : DFA ι (Fin n)) (r : Fin n → ℝ) (w : List ι) :
    (rowSupport (A.pushRow w r)).card ≤ (rowSupport r).card :=
  (Finset.card_le_card (pushRow_support (A := A) w (Finset.Subset.refl _))).trans
    (A.card_act_le _ _)

theorem roots_survive (A : DFA ι (Fin n)) (K : ℕ) (Y : Finset (Fin n)) (s : ℕ) :
    Survives A Y (roots A K Y s) := by
  apply possible_survives
  intro r hr w
  exact ⟨hr.1.push w, (support_bound A r w).trans hr.2⟩

@[simp] theorem roots_zero (A : DFA ι (Fin n)) (K : ℕ) (Y : Finset (Fin n)) :
    roots A K Y 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_,r,⟨_,hr⟩,_,he⟩ := mem_possible.mp hx
  exact not_lt_of_ge hr (Finset.card_pos.mpr ⟨x,mem_rowSupport.mpr he⟩)

theorem Witness.injective (h : Witness A K r)
    (hr : (rowSupport r).card ≤ s + 1) (hs : rowSupport r ⊆ Y) (hx : r x ≠ 0)
    (hw : A.act Y w ⊆ Y) (hu : UniqueOrigin Y (fun a => A.evalFrom a w) x)
    (hl : A.evalFrom x w ∉ roots A K Y s) :
    Set.InjOn (fun i => A.evalFrom i w) ↑(rowSupport r) := by
  apply (A.card_act_eq_iff _ _).mp
  apply le_antisymm (A.card_act_le _ _)
  by_contra hn
  have hc := Finset.card_le_card
    (pushRow_support (A := A) w (Finset.Subset.refl (rowSupport r)))
  have hsmall : (rowSupport (A.pushRow w r)).card ≤ s := by omega
  have he := hw (A.mem_act.mpr ⟨x,hs (mem_rowSupport.mpr hx),rfl⟩)
  exact hl (mem_possible.mpr ⟨he,A.pushRow w r,⟨h.push w,hsmall⟩,
    (pushRow_support (A := A) w hs).trans hw, by rwa [pushRow_at_unique hs hu]⟩)

theorem Witness.eligible {i j : Fin n} (h : Witness A K r)
    (hr : (rowSupport r).card ≤ s + 1) (hs : rowSupport r ⊆ Y) (hx : r x ≠ 0)
    (hi : r i ≠ 0) (hj : r j ≠ 0)
    (hw : A.act Y w ⊆ Y) (hu : UniqueOrigin Y (fun a => A.evalFrom a w) x)
    (hl : A.evalFrom x w ∉ roots A K Y s) :
    eligible A K Y (s+1) (A.evalFrom x w) {A.evalFrom i w, A.evalFrom j w} := by
  have hinj := h.injective hr hs hx hw hu hl
  have ht (a : Fin n) (ha : r a ≠ 0) : A.evalFrom a w ∈ rowSupport (A.pushRow w r) := by
    have ho : UniqueOrigin (rowSupport r) (fun b => A.evalFrom b w) a :=
      fun _ hb he => hinj hb (mem_rowSupport.mpr ha) he
    rw [mem_rowSupport, pushRow_at_unique (Finset.Subset.refl _) ho]
    exact ha
  refine ⟨A.pushRow w r, h.push w, (support_bound A r w).trans hr,
    (pushRow_support (A := A) w hs).trans hw, by rwa [pushRow_at_unique hs hu], ?_⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with h|h
  · exact h.symm ▸ ht i hi
  · exact (Finset.mem_singleton.mp h).symm ▸ ht j hj

end Cerny.Rowan
