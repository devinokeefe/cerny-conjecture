module

public import Cerny.RecordsWeightInput
public import Cerny.CodePhysical

/-! # G. Integer sizes on retained terminal cells. -/

@[expose] public section
noncomputable section

namespace Cerny.Weight

open Stat Diffuse Rowan

universe u

variable {n k T H B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z : Finset (Fin n)} {G F : Draw ι} {ρ c M E : ℝ}
    {a w : List ι} {p : Fin n → ℝ}

variable {J : ℕ} {b δ : ℝ}

def penalty (k : ℕ) (δ : ℝ) := 2 * (k + 1 : ℝ)^2 + k / δ

theorem penalty_pos (k : ℕ) (hδ : 0 < δ) : 0 < penalty k δ := by
  unfold penalty
  positivity

private theorem integer_gap {l : ℕ} (hne : l ≠ k) : (1:ℝ) ≤ |(l:ℝ) - k| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hl : (l:ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith only [hl, neg_le_abs ((l:ℝ) - k)]
  · have hl : (k:ℝ) + 1 ≤ l := by exact_mod_cast h
    linarith only [hl, le_abs_self ((l:ℝ) - k)]

theorem keep_integer {l : ℕ} {q : ℝ} (hb : 0 < b) (hr : |b - k| ≤ 1 / 10)
    (hδ : 0 < δ) (h : ¬ (|q-1| ≤ δ ∧ l = k)) :
    (l:ℝ) ≤ penalty k δ * (|b*q - l| + |q-1|) := by
  have hpos : 0 ≤ 2 * (k + 1 : ℝ)^2 := by positivity
  have hden : 0 ≤ (k:ℝ) / δ := by positivity
  unfold penalty
  by_cases hl : l = k
  · have hq := le_of_not_ge (fun hq => h ⟨hq, hl⟩)
    rw [hl]
    calc
      _ = (k:ℝ) / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hpos)
        (hq.trans (le_add_of_nonneg_left (abs_nonneg _))) hδ.le (add_nonneg hpos hden)
  have hb' : b ≤ (k:ℝ) + 1 := by linarith only [hr, (le_abs_self (b - k))]
  have hd : (k:ℝ) + 1 ≥ 1 := by simp
  let e := |b*q - l| + |q-1|
  have hdist : |(l:ℝ) - k| ≤ (k+1:ℝ)*e + 1/10 := by
    have h1 := mul_le_mul_of_nonneg_right hb' (abs_nonneg (q-1))
    have h2 := le_mul_of_one_le_left (abs_nonneg (b*q - l)) hd
    have h3 : |b*q - b| = b * |q-1| := by
      rw [show b*q-b = b*(q-1) by ring, abs_mul, abs_of_pos hb]
    dsimp [e]
    linarith only [abs_sub_le (l:ℝ) (b*q) k, abs_sub_le (b*q) b k,
      abs_sub_comm (l:ℝ) (b*q), hr, h1, h2, h3]
  have hgap := integer_gap hl
  have h4 : |(l:ℝ)-k| ≤ 2 * ((k+1:ℝ)*e) := by linarith only [hdist,hgap]
  calc
    (l:ℝ) ≤ (k+1:ℝ)*|(l:ℝ)-k| := by
      linarith only [le_abs_self ((l:ℝ)-k), le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) k) hgap]
    _ ≤ (k+1:ℝ)*(2*((k+1:ℝ)*e)) := by gcongr
    _ = 2*(k+1:ℝ)^2 * e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hden) (by dsimp [e]; positivity)

theorem counts_cell (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι) (x : Fin n) :
    counts A Y a x = ((cell A Y a x).card : ℝ) := by
  rw [counts_apply]
  calc
    _ = ∑ y ∈ Y, if A.evalFrom y a = x then (1:ℝ) else 0 :=
      Finset.sum_congr rfl fun y _ => by by_cases h : A.evalFrom y a = x <;> simp [h]
    _ = _ := by simp [cell]

def good (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (p : Fin n → ℝ)
    (a : List ι) (k : ℕ) (δ : ℝ) :=
  (retained A p a δ).filter fun x => (cell A Y a x).card = k

theorem input_of_deviation (hb : 0 < b) (hr : |b - k| ≤ 1 / 10)
    (hδ : 0 < δ)
    (hs : (∑ x, |b * p x - setRow Y x|) ≤ M)
    (hcost : ∑ x ∈ A.fullImage a, |A.pushRow a p x - 1| ≤ E) :
    Input A Y a (good A Y p a k δ) k (penalty k δ * (M+E)) := by
  let D := A.fullImage a
  let Q := good A Y p a k δ
  have hQ : Q ⊆ D := fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have hc : ∑ x ∈ D, ((cell A Y a x).card : ℝ) = (Y.card:ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise (s := Y) (t := D)
      (f := fun x => A.evalFrom x a) (fun x _ => A.mem_fullImage.mpr ⟨x,rfl⟩)
    unfold cell
    exact_mod_cast hnat.symm
  have hq : ∑ x ∈ D, setRow Q x = (Q.card:ℝ) := by
    rw [← sum_setRow Q]
    refine Finset.sum_subset (Finset.subset_univ D) ?_
    intro x _ hx
    have hnot : x ∉ Q := fun h => hx (hQ h)
    simp [setRow, hnot]
  have hmass : ∑ x ∈ D, |b*A.pushRow a p x - (cell A Y a x).card| ≤ M := by
    have hf := massAbs_push_le A a (b • p - setRow Y)
    rw [map_sub, map_smul] at hf
    have hh (x : Fin n) : A.pushRow a (setRow Y) x = ((cell A Y a x).card:ℝ) :=
      counts_cell A Y a x
    simp only [massAbs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hh] at hf
    exact (Finset.sum_le_univ_sum_of_nonneg (fun x => abs_nonneg _)).trans (hf.trans hs)
  have hpt (x : Fin n) (hx : x ∈ D) : ((cell A Y a x).card:ℝ) ≤ k * setRow Q x +
      penalty k δ * (|b*A.pushRow a p x - (cell A Y a x).card| + |A.pushRow a p x - 1|) := by
    by_cases h : x ∈ Q
    · have he := (Finset.mem_filter.mp h).2
      rw [show setRow Q x = 1 by simp [setRow, h], mul_one, he]
      exact le_add_of_nonneg_right (mul_nonneg (penalty_pos k hδ).le (by positivity))
    · rw [show setRow Q x = 0 by simp [setRow, h], mul_zero, zero_add]
      exact keep_integer hb hr hδ (fun hp => h (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hx,hp.1⟩,hp.2⟩))
  have hsum := Finset.sum_le_sum hpt
  rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum, hq, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hsum
  have hfinal := hsum.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hmass hcost) (penalty_pos k hδ).le))
  refine ⟨fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  by_cases hle : k * Q.card ≤ Y.card
  · rw [Nat.cast_sub hle, Nat.cast_mul]
    linarith only [hfinal]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
    exact mul_nonneg (penalty_pos k hδ).le (add_nonneg
      ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hs)
      ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hcost))

end Cerny.Weight

