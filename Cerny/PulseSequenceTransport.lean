module

public import Cerny.PulseSequenceVolume

/-!
# Marker amplification (8). Moving the list to the next section

At each step the current section Z is moved by the chosen return.
Only singleton outputs on the whole chart are kept. Old membership bits
can then be read exactly by appending the return to the old words.
No loss of entropy needs to be charged for a discarded site.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse.Sequential

open Finset Real

variable {σ κ γ : Type*} [DecidableEq σ] [DecidableEq κ] [DecidableEq γ]
    {Z I : Finset σ} {g : σ → σ} {a : σ → κ} {b : σ → γ}

theorem volume_image (hi : I ⊆ Z) (hinj : Set.InjOn g ↑I)
    (href : ∀ x ∈ I, ∀ y ∈ I, b (g y) = b (g x) → a y = a x) :
    volume (I.image g) b ≤ volume Z a := by
  rw [volume, sum_image hinj]
  apply le_trans (b := ∑ x ∈ I, log ((part Z a (a x)).card:ℝ))
  · apply sum_le_sum
    intro x hx
    have hs : part (I.image g) b (b (g x)) ⊆ (part Z a (a x)).image g := by
      intro z hz
      obtain ⟨hy',he⟩ := mem_filter.mp hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hy'
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hi hy,href x hx y hy he⟩,rfl⟩
    exact log_le_log (Nat.cast_pos.mpr (part_positive (mem_image_of_mem _ hx) _))
      (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le))
  apply sum_le_sum_of_subset_of_nonneg hi
  intro x hx _
  exact log_nonneg (by exact_mod_cast (show 1 ≤ (part Z a (a x)).card from part_positive hx _))

section Masks

open scoped Classical

variable {ι : Type*} {n B D J T : ℕ} {A : DFA ι (Fin n)}
    {Y X U : Finset (Fin n)} {L M : Finset (List ι)}
    {b₀ w : List ι} {x : Fin n}

def shift (L M : Finset (List ι)) (w : List ι) : Finset (List ι) :=
  L ∪ M.image (fun v => v ++ w)

theorem shift_size (h : M.card ≤ (J+1) * L.card) (w : List ι) :
    (shift L M w).card ≤ (J+1+1) * L.card := by
  rw [Nat.succ_mul, Nat.add_comm ((J+1)*L.card)]
  exact (card_union_le _ _).trans (Nat.add_le_add le_rfl (card_image_le.trans h))

theorem shift_room
    (hL : ∀ v ∈ L, IsReturn b₀ v ∧ v.length ≤ T)
    (hM : ∀ v ∈ M, IsReturn b₀ v ∧ v.length ≤ T + 3*J*B)
    (hw : w.length ≤ 2*B) (hb : b₀.length ≤ B) :
    ∀ v ∈ shift L M (w++b₀), IsReturn b₀ v ∧ v.length ≤ T + 3*(J+1)*B := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact ⟨(hL _ h).1, (hL _ h).2.trans (Nat.le_add_right _ _)⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  refine ⟨Or.inr ⟨u++w,(List.append_assoc _ _ _).symm⟩,?_⟩
  have := (hM _ hu).2
  rw [List.length_append, List.length_append, mul_add, add_mul]
  omega

theorem suffix_read {v : List ι}
    (h : A.act X v ⊆ Y) (hu : UniqueOrigin Y (fun y => A.evalFrom y w) x) :
    A.evalFrom x w ∈ A.act X (v++w) ↔ x ∈ A.act X v := by
  rw [A.act_append]
  constructor
  · intro hy
    obtain ⟨z,hz,he⟩ := A.mem_act.mp hy
    exact (hu z (h hz) he) ▸ hz
  exact fun hx => A.mem_act.mpr ⟨x,hx,rfl⟩

theorem suffix_refines (hM : ∀ v ∈ M, A.act X v ⊆ Y)
    (hU : ∀ x ∈ U, UniqueOrigin Y (fun y => A.evalFrom y w) x)
    (x : Fin n) (hx : x ∈ U) (y : Fin n) (hy : y ∈ U)
    (he : pattern A X (shift L M w) (A.evalFrom y w) =
      pattern A X (shift L M w) (A.evalFrom x w)) :
    refineColor (pattern A X M) (fun z => pattern A X L (A.evalFrom z w)) y =
      refineColor (pattern A X M) (fun z => pattern A X L (A.evalFrom z w)) x := by
  rw [refineColor, refineColor, Prod.mk.injEq, eq_pattern, eq_pattern]
  constructor
  · intro v hv
    rw [← suffix_read (hM v hv) (hU y hy), ← suffix_read (hM v hv) (hU x hx)]
    exact eq_pattern.mp he _ (mem_union_right _ (mem_image_of_mem _ hv))
  exact fun v hv => eq_pattern.mp he v (mem_union_left _ hv)

end Masks

end Cerny.Pulse.Sequential
