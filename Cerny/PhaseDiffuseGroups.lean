module

public import Cerny.PhaseDiffuseBalls

/-!
# G15. A fixed partition into large classes
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

variable {n L : ℕ} {Y : Finset (Fin n)} {M : Fin n → Fin n → ℝ} {t : ℝ}

theorem centers (U : Finset (Fin n)) (M : Fin n → Fin n → ℝ) (ht : 0 ≤ t) :
    ∃ J ⊆ U, (∀ x ∈ J, ∀ y ∈ J, x ≠ y → 4*t < rowDist M x y) ∧
      ∀ x ∈ U, ∃ y ∈ J, rowDist M y x ≤ 4*t := by
  classical
  let P := fun J : Finset (Fin n) => ∀ x ∈ J, ∀ y ∈ J, x ≠ y → 4*t < rowDist M x y
  let V := U.powerset.filter P
  have he : ∅ ∈ V := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [P]⟩
  obtain ⟨J, hJ, hmax⟩ := exists_max_image V card ⟨_, he⟩
  obtain ⟨hj, hp⟩ := mem_filter.mp hJ
  have hs := mem_powerset.mp hj
  refine ⟨J, hs, hp, ?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ J := by
    intro hm
    have hzero : rowDist M x x = 0 := by simp [rowDist]
    linarith only [ht, hzero, h x hm]
  have hu : insert x J ∈ V := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs), ?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · rw [row_symm]
      exact h _ hb'
    · exact h _ ha'
    exact hp _ ha' _ hb' hab
  have hh := hmax _ hu
  rw [card_insert_of_notMem hn] at hh
  omega

structure Grouped (X : Finset (Fin n)) (cl : Fin n → Fin n)
    (M : Fin n → Fin n → ℝ) (L : ℕ) (t : ℝ) : Prop where
  large : ∀ x ∈ X, L ≤ (X.filter fun y => cl y = cl x).card
  close : ∀ x ∈ X, ∀ y ∈ X, cl x = cl y → rowDist M x y ≤ t

theorem large_groups (Y : Finset (Fin n)) (M : Fin n → Fin n → ℝ) (L : ℕ) (ht : 0 ≤ t) :
    ∃ X ⊆ Y, ∃ cl, Grouped X cl M L (8*t) ∧ Y \ X ⊆ small Y M t L := by
  classical
  obtain ⟨J, hj, hsep, hcover⟩ := centers (Y \ small Y M t L) M ht
  let X := Y.filter fun x => ∃ j ∈ J, rowDist M j x ≤ 4*t
  have h (x : Fin n) : ∃ j : Fin n, (J.Nonempty → j ∈ J) ∧
      ∀ i ∈ J, rowDist M j x ≤ rowDist M i x := by
    by_cases hn : J.Nonempty
    · obtain ⟨j, h₁, h₂⟩ := exists_min_image J (fun i => rowDist M i x) hn
      exact ⟨j, fun _ => h₁, h₂⟩
    exact ⟨x, fun h => (hn h).elim, fun i hi => (hn ⟨i, hi⟩).elim⟩
  choose cl hcl hmin using h
  have hx (x : Fin n) (ha : x ∈ X) : cl x ∈ J ∧ rowDist M (cl x) x ≤ 4*t := by
    obtain ⟨i, hi, hm⟩ := (mem_filter.mp ha).2
    exact ⟨hcl x ⟨i, hi⟩, (hmin x _ hi).trans hm⟩
  refine ⟨X, filter_subset _ _, cl, ⟨?_, ?_⟩, ?_⟩
  · intro x ha
    have hg := (hx _ ha).1
    have hb : L < (ball Y M (2*t) (cl x)).card := by
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp (hj hg)
      exact lt_of_not_ge fun he => h₂ (mem_filter.mpr ⟨h₁, he⟩)
    apply hb.le.trans
    apply card_le_card
    intro y hy
    obtain ⟨hy, hh⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hy, _, hg, by linarith only [ht, hh]⟩, ?_⟩
    by_contra hn
    have ht₁ := hsep _ (hcl y ⟨_, hg⟩) _ hg hn
    linarith only [ht₁, hh, hmin y _ hg, row_triangle M (cl y) y (cl x), row_symm M y (cl x)]
  · intro x ha y hb he
    have hh := (hx _ ha).2
    rw [he] at hh
    linarith only [hh, (hx _ hb).2, row_triangle M x (cl y) y, row_symm M (cl y) x]
  intro x ha
  obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
  by_contra he
  exact hn (mem_filter.mpr ⟨ha, hcover x (mem_sdiff.mpr ⟨ha, he⟩)⟩)

end Cerny.Diffuse
