module

public import Cerny.RecordsStopOptimize
public import Cerny.PhaseRowanReadout

/-!
# Stopped product. Size of the retained terminal family
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {δ : ℝ} {K : ℕ} {u v : List ι}

def retained (A : DFA ι (Fin n)) (p : Fin n → ℝ) (u : List ι) (δ : ℝ) :=
  (A.fullImage u).filter fun x => |A.pushRow u p x - 1| ≤ δ

theorem wordFibre_total (A : DFA ι (Fin n)) (v : List ι) :
    (∑ y, ((A.wordFibre v y).card : ℝ)) = n := by
  have h : (∑ y, (A.wordFibre v y).card) = n := by
    unfold DFA.wordFibre
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun x => A.evalFrom x v)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    simp
  exact_mod_cast h

theorem coverage (A : DFA ι (Fin n)) (p : Fin n → ℝ) (hδ : 0 < δ) (hk : 0 < K)
    (hsub : A.fullImage v ⊆ A.fullImage u) :
    let T := retained A p u δ
    (A.rank v : ℝ) ≤ (live A T v K).card +
      (∑ y ∈ A.fullImage u, |A.pushRow u p y - 1|) / δ + n / (K : ℝ) := by
  intro T
  let L := live A T v K
  have hs (x : Fin n) (hx : x ∈ A.fullImage v) :
      (1 : ℝ) ≤ setRow L x + |A.pushRow u p x - 1| / δ + (A.wordFibre v x).card / (K:ℝ) := by
    have hp : 0 ≤ setRow L x := by unfold setRow; split <;> norm_num
    have ha : 0 ≤ |A.pushRow u p x - 1| / δ := by positivity
    have hb : 0 ≤ (A.wordFibre v x).card / (K:ℝ) := by positivity
    by_cases h1 : (A.wordFibre v x).card ≤ K
    · by_cases h2 : |A.pushRow u p x - 1| ≤ δ
      · have hi : x ∈ L := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hsub hx, h2⟩, hx, h1⟩
        rw [setRow, ite_eq_left hi]
        linarith only [ha, hb]
      · have hh := (one_le_div hδ).mpr (le_of_not_ge h2)
        linarith only [hp, hb, hh]
    · have hh := (one_le_div (Nat.cast_pos.mpr hk : (0:ℝ) < K)).mpr
        (Nat.cast_le.mpr (le_of_not_ge h1))
      linarith only [hp, ha, hh]
  have ht := Finset.sum_le_sum hs
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div] at ht
  apply ht.trans
  have hl : (∑ x ∈ A.fullImage v, setRow L x) ≤ L.card := by
    rw [← sum_setRow L]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro x _ _
    unfold setRow
    split <;> norm_num
  apply add_le_add (add_le_add hl (div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)) hδ.le))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (wordFibre_total A v).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)

end Cerny.Rowan
