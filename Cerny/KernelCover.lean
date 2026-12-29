module

public import Cerny.KernelSpace

/-! # Common selector. Passing support from one chart to another -/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

def active (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D : List ι) :=
  possible Y (Null A D)

/-- A single transport gives both a lower bound on supported coordinates
and an image meeting every large evaluation class. -/
theorem visible (D : List ι) (hi : A.act X w ⊆ Y) :
    ∃ Z ⊆ active A Y D, X.card ≤ Z.card + (X \ active A X D).card +
      2*(X.card - (A.act X w).card) ∧
      ∀ y ∈ Z, ∀ x, eval A Y D x = eval A Y D y → x ∈ A.act X w := by
  obtain ⟨I,hi',hu⟩ := remove_bad_origins X ∅ (fun y => A.evalFrom y w)
  rw [card_empty, add_zero] at hi'
  change I.card ≤ 2*(X.card - (A.act X w).card) at hi'
  let S := active A X D \ I
  have hs : active A X D ⊆ X := possible_subset _ _
  have hgood (x) (hx : x ∈ S) :
      UniqueOrigin X (fun y => A.evalFrom y w) x ∧
      ∃ r ∈ space A X D, r x ≠ 0 := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    obtain ⟨hx,r,hr,hsub,hne⟩ := mem_possible.mp ha
    exact ⟨(hu _ hx hb).1,r,⟨hr,hsub⟩,hne⟩
  have hinj : Set.InjOn (fun y => A.evalFrom y w) ↑S :=
    fun _ hx y hy he => (hgood y hy).1 _ (hs (mem_sdiff.mp hx).1) he
  refine ⟨A.act S w,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := A.mem_act.mp hy
    obtain ⟨hxr,r,hr,hne⟩ := hgood x hx
    exact mem_possible.mpr ⟨hi (A.mem_act.mpr ⟨x,hs (mem_sdiff.mp hx).1,rfl⟩),_,
      (transport hr hi).1,(transport hr hi).2,by rw [pushRow_at_unique hr.2 hxr]; exact hne⟩
  · rw [(A.card_act_eq_iff S w).mpr hinj, card_sdiff_of_subset hs]
    have hh : (active A X D).card - I.card ≤ S.card := le_card_sdiff _ _
    omega
  intro y hy x he
  obtain ⟨z,hz,rfl⟩ := A.mem_act.mp hy
  obtain ⟨hzr,r,hr,hne⟩ := hgood z hz
  have h := eval_eq.mp he _ (transport hr hi)
  rw [pushRow_at_unique hr.2 hzr] at h
  exact pushRow_support (A := A) w hr.2 (mem_rowSupport.mpr (by rw [h]; exact hne))

theorem transfer (D : List ι) (hi : A.act X w ⊆ Y) :
    X.card ≤ (active A Y D).card + (X \ active A X D).card +
      2*(X.card - (A.act X w).card) := by
  obtain ⟨_,hz,hh,_⟩ := visible D hi
  have := card_le_card hz
  omega

theorem covered (hi : A.act Y w ⊆ Y)
    (hc : (Y \ active A Y D).card + 2*(Y.card - (A.act Y w).card) ≤ M) :
    wide A Y D M ⊆ A.act Y w := by
  obtain ⟨Z,hz,hh,he⟩ := visible D hi
  have hsub : Z ⊆ Y := hz.trans (possible_subset _ _)
  intro x hx
  obtain ⟨_,hx⟩ := mem_wide.mp hx
  rw [class_eq] at hx
  by_contra hn
  have hcut : (Y.filter fun y => eval A Y D y = eval A Y D x) ⊆ Y \ Z := by
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨hy,fun hyz => hn (he y hyz x hy'.symm)⟩
  have hle := card_le_card hcut
  rw [card_sdiff_of_subset hsub] at hle
  omega

end Cerny.Kernel
