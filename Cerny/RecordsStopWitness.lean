module

public import Cerny.RecordsStopRecovery

/-!
# Common selector. Witnesses annihilating one small terminal test

The family is the union over all tests. It need not be a vector space.
Every nonzero witness has at least three support labels and total zero.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

def Witness (A : DFA ι (Fin n)) (K : ℕ) (r : Fin n → ℝ) : Prop :=
  ∃ t : List ι, ∃ y ∈ A.fullImage t, (A.wordFibre t y).card ≤ K ∧
    ∀ v : List ι, A.pushRow (v ++ t) r y = 0

variable {K : ℕ} {β : ℝ} {r : Fin n → ℝ}

theorem Witness.push (h : Witness A K r) (w : List ι) :
    Witness A K (A.pushRow w r) := by
  obtain ⟨t,y,hy,hK,hz⟩ := h
  exact ⟨t,y,hy,hK,fun v => by
    rw [← DFA.pushRow_append, ← List.append_assoc]
    exact hz _⟩

theorem Witness.zero (h : Witness A K r) (hc : A.StronglyConnected)
    (hs : A.Synchronizing) : ∑ x, r x = 0 := by
  obtain ⟨t,y,hy,_,hz⟩ := h
  obtain ⟨x,hx⟩ := A.mem_fullImage.mp hy
  obtain ⟨u,hu⟩ := hs
  obtain ⟨w,hw⟩ := hc (A.evalFrom A.start u) x
  have he (a) : A.evalFrom a (u ++ w ++ t) = y := by
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, hu a A.start, hw, hx]
  simpa only [DFA.pushRow_apply, he, ↓reduceIte] using hz (u ++ w)

theorem Witness.siblings (h : Witness A K r) (hc : A.StronglyConnected)
    (hs : A.Synchronizing) (hl : A.LargeCongruences β) (hb : (K:ℝ) < β * n)
    {x : Fin n} (hx : r x ≠ 0) :
    ∃ i j, r i ≠ 0 ∧ r j ≠ 0 ∧ i ≠ x ∧ j ≠ x ∧ i ≠ j := by
  have he : ∃ i, i ≠ x ∧ r i ≠ 0 := by
    by_contra! hn
    have hz := h.zero hc hs
    rw [Finset.sum_eq_single x (fun i _ hi => hn i hi) (by simp)] at hz
    exact hx hz
  obtain ⟨i,hi,hri⟩ := he
  by_contra hn
  have hsub : rowSupport r ⊆ {i,x} := by
    intro j hj
    by_cases hji : i = j
    · exact hji ▸ Finset.mem_insert_self _ _
    by_cases hjx : j = x
    · simp [hjx]
    exact (hn ⟨i,j,hri,mem_rowSupport.mp hj,hi,hjx,hji⟩).elim
  obtain ⟨t,y,hy,hK,hz⟩ := h
  have hsize : ((A.wordFibre t y).card : ℝ) < β * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hK).trans_lt hb
  have hf (a : Fin n) : setRow (A.wordFibre t y) a ≠ 0 ↔ a ∈ A.wordFibre t y := by
    simp [setRow]
  obtain ⟨S, _, _, hsep⟩ :=
    A.exists_suffix_menu hl (A.wordFibre_nonempty.mpr hy) hsize hf
  obtain ⟨v,_,hne⟩ := hsep i x hi
  have hne' : A.evalFrom i (v ++ t) ≠ A.evalFrom x (v ++ t) := by
    intro eq
    apply hne
    simp only [DFA.pullColumn_apply, setRow, DFA.mem_wordFibre, ← DFA.evalFrom_of_append, eq]
  have hiu : UniqueOrigin {i,x} (fun a => A.evalFrom a (v ++ t)) i := by
    intro a ha he
    rcases Finset.mem_insert.mp ha with h|h
    · exact h
    · rw [Finset.mem_singleton.mp h] at he
      exact (hne' he.symm).elim
  have hxu : UniqueOrigin {i,x} (fun a => A.evalFrom a (v ++ t)) x := by
    intro a ha he
    rcases Finset.mem_insert.mp ha with h|h
    · rw [h] at he
      exact (hne' he).elim
    · exact Finset.mem_singleton.mp h
  have hu (a : Fin n) (ha : r a ≠ 0)
      (hu : UniqueOrigin {i,x} (fun b => A.evalFrom b (v ++ t)) a) :
      A.evalFrom a (v ++ t) ≠ y := by
    intro he
    have ht := pushRow_at_unique hsub hu
    rw [he, hz] at ht
    exact ha ht.symm
  apply hne
  simp [DFA.pullColumn_apply, setRow, ← DFA.evalFrom_of_append, hu i hri hiu, hu x hx hxu]

end Cerny.Rowan
