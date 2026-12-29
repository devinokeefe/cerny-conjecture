module

public import Cerny.KernelProject
public import Cerny.RecordsStopSparse

/-! # Ratio four. The price of a nonsingleton evaluation class -/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan Pulse Pulse.Sequential
open scoped Classical

universe u

variable {S : Sequence.{u}} {n B d M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {R : Draw ι} {ρ ε : ℝ}

theorem many_classmates (hx : x ∈ wide A Y D 1) (f : Fin n → Fin n → ℝ)
    (p : ℝ) (hp : 0 ≤ p) (hf : ∀ y, 0 ≤ f x y)
    (h : ∀ y ∈ Y, y ≠ x → 1 ≤ p + f x y) :
    1 ≤ 2*p + 2*localCost Y (eval A Y D) f x := by
  let C := part Y (eval A Y D) (eval A Y D x)
  obtain ⟨hy,hc⟩ := mem_wide.mp hx
  rw [class_eq] at hc
  have htwo : 2 ≤ (C.card:ℝ) := by
    exact_mod_cast (show 2 ≤ C.card from hc)
  have hx' : x ∈ C := mem_filter.mpr ⟨hy,rfl⟩
  have hs : ∑ y ∈ C, (1:ℝ) ≤ ∑ y ∈ C, ((if y = x then (1:ℝ) else 0) + p + f x y) := by
    apply sum_le_sum
    intro y hy'
    split
    · subst y
      have hz := hf x
      linarith
    · simpa using h y (mem_filter.mp hy').1 (by assumption)
  simp [sum_add_distrib,hx'] at hs
  change 1 ≤ 2*p + 2*((∑ y ∈ C, f x y) / C.card)
  rw [← mul_div_assoc,← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < (C.card:ℝ))]
  linarith only [htwo,hs]

theorem class_test (hr : R.Returns A Y) (ht : thinOn A Y R M ε)
    {I : R.Ω → Finset (Fin n)}
    (hi : ∀ i, x ∉ I i →
      UniqueOrigin Y (fun z => A.evalFrom z (R.word i)) x ∧
      A.evalFrom x (R.word i) ∉ wide A Y D M)
    (hx : x ∈ Y) (hy : y ∈ Y) (hne : y ≠ x) :
    1 ≤ (R.law.prob (fun i => x ∈ I i) + ε) + Marker.dist A (eval A Y D) R [] x y := by
  let C := fun z => part Y (eval A Y D) (eval A Y D z)
  let T := fun z => if (C z).card ≤ M then C z else ∅
  have hs : ∀ z, (T z).card ≤ M := by intro z; unfold T; split <;> simp_all only [card_empty,Nat.zero_le]
  let E := fun i => A.evalFrom x (R.word i) ≠ A.evalFrom y (R.word i) ∧
      A.evalFrom y (R.word i) ∈ T (A.evalFrom x (R.word i))
  let F := fun i => eval A Y D (A.evalFrom x (R.word i)) ≠
      eval A Y D (A.evalFrom y (R.word i))
  have hb : R.law.prob (fun i => ¬ x ∈ I i) ≤
      R.law.prob (fun i => E i ∨ F i) := by
    apply R.law.prob_mono
    intro i h
    refine or_iff_not_imp_right.mpr fun hf => ?_
    have he := not_not.mp hf
    obtain ⟨hu,hw⟩ := hi i h
    have hc : (C (A.evalFrom x (R.word i))).card ≤ M := by
      refine le_of_not_gt fun h' => hw (mem_wide.mpr ⟨hr i (A.mem_act.mpr ⟨x,hx,rfl⟩),?_⟩)
      rw [class_eq]
      exact h'
    refine ⟨fun h' => hne (hu y hy h'.symm),?_⟩
    simp only [T,hc,↓reduceIte]
    exact mem_filter.mpr ⟨hr i (A.mem_act.mpr ⟨y,hy,rfl⟩),he.symm⟩
  rw [R.law.prob_not] at hb
  have hl : R.law.prob E ≤ ε := ht x hx y hy T hs
  have hh := hb.trans (R.law.prob_or_le E F)
  have he : Marker.dist A (eval A Y D) R [] x y = R.law.prob F := by
    simp [Marker.dist,F]
  rw [he]
  linarith only [hl,hh]

end Cerny.Kernel
