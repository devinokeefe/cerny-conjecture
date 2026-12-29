module

public import Cerny.RecordsModelRoute
public import Cerny.RecordsModelObserved

/-!
# Success in (55) after the common insertion

The unshifted observation tests equations indexed by h. A left
insertion pays for routing the conflicts and a right insertion
transfers the resulting lower bound on success probabilities.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

open Chart

variable {C α : ℝ}

def test (A : DFA ι (Fin n)) (Y Z : Finset (Fin n)) (a : List ι)
    (W : Submodule ℚ (Fin n → ℚ)) (L R : Draw ι) (h : List ι) (j : R.Ω) : ℝ :=
  L.law.prob fun i => Observed A Y W Z (h ++ (R.word j ++ a)) (run A Y a L R [] i j)

theorem Frame.pay (f : Frame A Y a W L R H d C α ε)
    (g : Lift A Y W L Z K π) (hp : 0 < π) (h : List ι) (j : R.Ω) :
    flag (¬ π/4 ≤ test A Y Z a W L R h j) * (π/4) ≤
      (L.law.transport (fun i => run A Y a L R [] i j)).lone
        (L.law.transport (fun i => run A Y a L R h i j)) +
      ∑ x ∈ Z, L.law.prob (fun i => seen A Y (L.word i) x (run A Y a L R h i j)) := by
  by_cases hs : π/4 ≤ test A Y Z a W L R h j
  · rw [flag_of_false (not_not.mpr hs),zero_mul]
    exact add_nonneg (FiniteLaw.lone_nonneg ..) (sum_nonneg fun _ _ => L.law.prob_nonneg _)
  rw [flag_of_true hs,one_mul]
  let P := Observed A Y W Z (h ++ (R.word j ++ a))
  let Bad := fun x i => seen A Y (L.word i) x (run A Y a L R h i j)
  have hv : π ≤ L.law.prob (fun i => P (run A Y a L R h i j)) +
      ∑ x∈Z, L.law.prob (Bad x) := by
    apply le_trans g.probability
    apply le_trans _ (add_le_add le_rfl (L.law.prob_exists_le_sum Z Bad))
    apply le_trans _ (L.law.prob_or_le _ _)
    apply L.law.prob_mono
    intro i hi
    by_cases hb : ∃ x∈Z, Bad x i
    · exact Or.inr hb
    exact Or.inl (observed_of_good f.base hi (fun x hx hh => hb ⟨x,hx,hh⟩))
  have hw := compare L.law (fun i => run A Y a L R h i j)
    (fun i => run A Y a L R [] i j) P
  unfold test at hs
  linarith only [hp,lt_of_not_ge hs,hv,hw]

theorem Frame.fail (f : Frame A Y a W L R H d C α ε)
    (g : Lift A Y W L Z K π) (hp : 0 < π) (hh : h.length ≤ n) :
    R.law.prob (fun j => ¬ π/4 ≤ test A Y Z a W L R h j) ≤
      (ε + K*(3*ε+3*d/Y.card))/(π/4) := by
  rw [le_div_iff₀ (by positivity), FiniteLaw.prob, ← R.law.mean_mul]
  apply le_trans (R.law.mean_mono (f.pay g hp h))
  rw [R.law.mean_add,R.law.mean_sum]
  apply add_le_add (f.insert.right h (by omega))
  have hs (x : Fin n) (_ : x ∈ Z) :
      R.law.mean (fun j => L.law.prob (fun i =>
        seen A Y (L.word i) x (run A Y a L R h i j))) ≤
      3*ε + 3*d/Y.card := by
    unfold FiniteLaw.prob
    rw [R.law.mean_comm]
    exact f.seen_bound x hh
  apply (sum_le_sum hs).trans
  rw [sum_const,nsmul_eq_mul]
  have hε := f.nonneg
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g.bounded) (by positivity)

end Cerny.Model

