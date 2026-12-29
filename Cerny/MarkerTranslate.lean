module

public import Cerny.MarkerMetric

/-!
# G. Propagating the disagreement bound through all short translates

Joint frequency controls the same two labels before every translation.
We need no uniformity over the translated labels in the law of L.
-/

@[expose] public section
noncomputable section
namespace Cerny.Marker

open Finset Stat Real

universe u v

variable {n : ℕ} {ι : Type u} {σ : Type v} {A : DFA ι (Fin n)}
  {b : List ι} {R L : Draw ι} {P : Fin n → σ} {Y V : Finset (Fin n)}
  {a τ : ℝ}

@[simp] theorem dist_same (A : DFA ι (Fin n)) (P : Fin n → σ) (R : Draw ι) (b : List ι)
    (x : Fin n) : dist A P R b x x = 0 := by
  simp [dist, FiniteLaw.prob]

theorem dist_triangle (A : DFA ι (Fin n)) (P : Fin n → σ) (R : Draw ι) (b : List ι)
    (x y z : Fin n) :
    dist A P R b x y ≤ dist A P R b x z + dist A P R b y z := by
  unfold dist
  refine le_trans (b := R.law.prob (fun j =>
    P (A.evalFrom x (R.word j ++ b)) ≠ P (A.evalFrom z (R.word j ++ b)) ∨
    P (A.evalFrom y (R.word j ++ b)) ≠ P (A.evalFrom z (R.word j ++ b))))
    (R.law.prob_mono ?_) (R.law.prob_or_le _ _)
  intro j hj
  by_cases he : P (A.evalFrom x (R.word j ++ b)) = P (A.evalFrom z (R.word j ++ b))
  · exact Or.inr (fun h => hj (he.trans h.symm))
  exact Or.inl he

theorem translates (hn : 1 < (n:ℝ)) (ha : τ ≤ a) (ht : 0 ≤ τ)
    (hf : ∀ x ∈ V, ∀ y ∈ V, (n:ℝ)^(-τ) < freq A Y L x y)
    (hd : ∀ x ∈ V, ∀ y ∈ V, dist A P R b x y ≤ (n:ℝ)^(-a))
    (hi : ∀ x y, x ≠ y → ∀ w : List ι, w.length ≤ n →
      (n:ℝ)^(-a) < freq A Y L x y → A.evalFrom x w ≠ A.evalFrom y w)
    (hc : ∀ x y, ∀ w : List ι, w.length ≤ n →
      freq A Y L x y * (dist A P R b (A.evalFrom x w) (A.evalFrom y w) -
        dist A P R b x y) ≤ (n:ℝ)^(-a)) :
    A.Protected V n ∧
      ∀ w : List ι, w.length ≤ n → ∀ i ∈ V, ∀ j ∈ V,
        dist A P R b (A.evalFrom i w) (A.evalFrom j w) ≤ 2*(n:ℝ)^(-a+τ) := by
  have hp := zero_lt_one.trans hn
  constructor
  · intro w hw i hi' j hj' he
    by_contra hne
    exact hi i j hne w hw (lt_of_le_of_lt
      (rpow_le_rpow_of_exponent_le hn.le (neg_le_neg ha)) (hf i hi' j hj')) he
  intro w hw i hi' j hj'
  have hq := hf i hi' j hj'
  have hz : 0 < freq A Y L i j := lt_trans (by positivity) hq
  have hh : dist A P R b (A.evalFrom i w) (A.evalFrom j w) -
      dist A P R b i j ≤ (n:ℝ)^(-a+τ) := by
    apply le_of_mul_le_mul_left _ hz
    refine (hc i j w hw).trans ?_
    calc
      _ = (n:ℝ)^(-τ) * (n:ℝ)^(-a+τ) := by
        rw [← rpow_add hp, show -τ+(-a+τ) = -a by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right hq.le (by positivity)
  have he : (n:ℝ)^(-a) ≤ (n:ℝ)^(-a+τ) :=
    rpow_le_rpow_of_exponent_le hn.le (le_add_of_nonneg_right ht)
  linarith only [hh, he, hd i hi' j hj']

end Cerny.Marker
