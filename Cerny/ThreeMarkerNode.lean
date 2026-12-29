module

public import Cerny.ThreeMarkerLogic

/-!
# First tree (6)–(9). Joining tested subtrees

A label marked in the tail is singleton at a regular node on its
witnessing path. A regular node before that point can be continued
with surviving singleton counts for all three labels.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Tree

open Finset Stat Diffuse
open scoped Classical

variable {n K B J : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y Z T B₀ C : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' : Fin n → ℝ} {e d : ℝ} {h v w : List ι}
    {I : Finset (Finset (Fin n))} {m : Code ι} {head : Bool}

theorem Tested.sub {m' : Code ι} (ht : Tested A Y B₀ ρ m v T)
    (h : m'.words ⊆ m.words) : Tested A Y B₀ ρ m' v T :=
  ⟨ht.three,fun u hu => ht.fit u (h hu),fun u hu => ht.avoid u (h hu)⟩

variable (a : Data A Y G ρ ρ' Z B₀ h B K e d)
include a

theorem local_single (ht : Tested A Y B₀ ρ m v T) (hw : A.act Y w ⊆ Z)
    (hm : w ∈ m.words) (hr : regular A Y B₀ w (A.hits Z v T)) :
    (∃ x ∈ T, oneAt A Y (w++v) x) → T ⊆ A.act Y (w++v) := by
  unfold regular at hr
  rw [hits_suffix hw] at hr
  rintro ⟨x,hx,ho⟩ y hy
  have hh := three a (show A.hits Y (w++v) T ⊆ Y from filter_subset _ _) (ht.fit w hm) hr
  exact present_of_one (ones_of_one ht.three hh hr (ht.avoid _ hm) hx ho y hy)

theorem local_all (ht : Tested A Y B₀ ρ m v T) (hw : A.act Y w ⊆ Z)
    (hm : w ∈ m.words) (hr : regular A Y B₀ w (A.hits Z v T)) :
    T ⊆ A.act Y (w++v) → ∀ x ∈ T, oneAt A Y (w++v) x := by
  unfold regular at hr
  rw [hits_suffix hw] at hr
  have hh := three a (show A.hits Y (w++v) T ⊆ Y from filter_subset _ _) (ht.fit w hm) hr
  exact ones_of_present ht.three hh

theorem leaf (hw : A.act Y w ⊆ Z) (hi : I = ∅) :
    Ensures false A Y B₀ ρ K Z I w (Code.point w) := by
  intro v T _ ht
  have hm : w ∈ (Code.point w).words := mem_singleton_self _
  refine ⟨?_,local_all a ht hw hm,?_⟩
  · intro he
    have hr : regular A Y B₀ w (A.hits Z v T) := by simpa [hi] using he
    exact local_single a ht hw hm hr
  · simp

omit a in
theorem restart
    (h : Ensures false A Y B₀ ρ K Z (candidates n K) w m) (hi : I = ∅) :
    Ensures true A Y B₀ ρ K Z I w m := by
  intro v T hc ht
  have hp := h v T hc ht
  have hs := hp.sound (Or.inr (Or.inr hc))
  exact ⟨fun _ => hs,hp.lift,fun _ hr hx => hp.lift (by simpa [hi] using hr) (hs hx)⟩

theorem combine (hw : A.act Y w ⊆ Z) (F : Finset G.Ω) [Nonempty ↥F]
    (hg : ∀ C ∈ candidates n K, fits ρ (A.hits Y w C) → regular A Y B₀ w C →
      ∃ i ∈ F, regular A Y B₀ (G.word i++w) C ∧
        ∀ y ∈ A.hits Y w C, (cell A Y (G.word i) y).card = 1)
    (m : ↥F → Code ι)
    (hm : ∀ i : ↥F, Ensures head A Y B₀ ρ K Z
      (Menu.left I (pending A Y B₀ ρ G w) i.val) (G.word i.val++w) (m i)) :
    Ensures head A Y B₀ ρ K Z I w (Code.join head w m) := by
  intro v T hc ht
  let C := A.hits Z v T
  have ho : w ∈ (Code.join head w m).words := Code.mem_join.mpr (Or.inl rfl)
  have hf : fits ρ (A.hits Y w C) := by
    rw [show C = A.hits Z v T from rfl, hits_suffix hw]
    exact ht.fit w ho
  have hs i := hm i v T hc (ht.sub fun z hz => Code.mem_join.mpr (.inr ⟨i,hz⟩))
  refine principle_step hs (fun i => back (a.returns _)) ?_ ?_
    (fun hr => local_single a ht hw ho hr) (fun hr => local_all a ht hw ho hr)
  · intro hn hi i
    exact or_iff_not_imp_left.mpr fun hr => mem_filter.mpr ⟨hi,hf,hn,hr⟩
  · intro hr hp
    obtain ⟨i,hi,hi',hnext⟩ := hg _ hc hf hr
    rw [hits_suffix hw] at hnext
    refine ⟨⟨i,hi⟩,hi',?_⟩
    rw [List.append_assoc]
    exact survives hp hnext

end Cerny.Triple.Tree
