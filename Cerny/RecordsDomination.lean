module

public import Cerny.RecordsFullInput

/-!
# S2. Domination by two randomized returns

The first return mixes all inputs. A random short route then puts
weight at least 1/n² at each point before applying B. Coordinatewise
domination persists under B and the independent second mixer.
-/

@[expose] public section

noncomputable section

namespace Cerny

theorem wordLaw_domination {ι σ Ω : Type*} [Fintype σ] [Fintype Ω]
    (A : DFA ι σ) (p : FiniteLaw Ω) (W : Ω → List ι) {μ ν : FiniteLaw σ} {c : ℝ}
    (h : ∀ x, c * ν.wt x ≤ μ.wt x) (y : σ) :
    c * (A.wordLaw p W ν).wt y ≤ (A.wordLaw p W μ).wt y := by
  rw [wordLaw_eq, wordLaw_eq, FiniteLaw.wt_mixture, FiniteLaw.wt_mixture,
    FiniteLaw.mean, FiniteLaw.mean, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) ((outputLaw A p W x).nonneg _)

namespace Scale.FullInput

universe u

variable {n H b d d₀ : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {B : List ι}
    {Ω : Type} [Fintype Ω] {α δ : ℝ} {p : FiniteLaw Ω} {W : Ω → List ι}
    (f : FullInput A B H b d d₀ α δ p W)

include f

theorem domination_route (hc : A.StronglyConnected) (hn : 2 ≤ n)
    (μ ν : FiniteLaw (Fin n)) :
    ∃ (Λ : Type) (_ : Fintype Λ) (e : FiniteLaw Λ) (v : Λ → List ι),
      (∀ j, (v j).length ≤ n) ∧ ∀ x,
        (1 / 2 : ℝ) * (A.wordLaw ((p.prod e).prod p)
          (fun t => ((W t.1.1 ++ B) ++ (v t.1.2 ++ B)) ++ (W t.2 ++ B)) ν).wt x ≤
        (A.wordLaw ((p.prod e).prod p)
          (fun t => ((W t.1.1 ++ B) ++ (v t.1.2 ++ B)) ++ (W t.2 ++ B)) μ).wt x := by
  obtain ⟨e, v, hv, hs⟩ := smoothing_routes hc
  rw [Fintype.card_fin] at hv hs
  let V := fun t : Ω × (Fin n × Fin n) => (W t.1 ++ B) ++ v t.2
  let U := fun i : Ω => B ++ (W i ++ B)
  have hm : Mixer A (p.prod e) V ((n : ℝ) ^ (-12 : ℝ)) := (f.mixer.suffix B).append e v
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hε : (n : ℝ) ^ (-12 : ℝ) ≤ 1 / (n : ℝ)^2 := by
    have hl := Real.rpow_le_rpow_of_exponent_le hn' (show (-12:ℝ) ≤ -2 by norm_num)
    rwa [Real.rpow_neg (Nat.cast_nonneg n) 2, Real.rpow_two, ← one_div] at hl
  have hcmp (x : Fin n) :
      (1 / 2 : ℝ) * (A.wordLaw (p.prod e) V ν).wt x ≤
        (A.wordLaw (p.prod e) V μ).wt x := by
    have hdiff := (le_abs_self _).trans
      (((A.wordLaw (p.prod e) V ν).abs_wt_sub_le_lone _ x).trans (hm.inputs ν μ))
    have hlow : (n : ℝ) ^ (-12 : ℝ) ≤ (A.wordLaw (p.prod e) V μ).wt x := by
      unfold V
      rw [A.wt_wordLaw_append p e (fun i => W i ++ B) v μ x]
      exact hε.trans (hs _ x)
    linarith only [hdiff, hlow]
  refine ⟨Fin n × Fin n, inferInstance, e, v, hv, ?_⟩
  intro x
  have hx := wordLaw_domination A p U hcmp x
  rw [← DFA.wt_wordLaw_append, ← DFA.wt_wordLaw_append] at hx
  simpa only [V, U, List.append_assoc] using hx

theorem domination (hc : A.StronglyConnected) (hn : 2 ≤ n)
    (μ ν : FiniteLaw (Fin n)) :
    ∃ (Λ : Type) (_ : Fintype Λ) (e : FiniteLaw Λ) (v : Λ → List ι),
      (∀ j, (v j).length ≤ b) ∧ ∀ x,
        (1 / 2 : ℝ) * (A.wordLaw ((p.prod e).prod p)
          (fun t => ((W t.1.1 ++ B) ++ (v t.1.2 ++ B)) ++ (W t.2 ++ B)) ν).wt x ≤
        (A.wordLaw ((p.prod e).prod p)
          (fun t => ((W t.1.1 ++ B) ++ (v t.1.2 ++ B)) ++ (W t.2 ++ B)) μ).wt x := by
  obtain ⟨Λ, hΛ, e, v, hv, he⟩ := f.domination_route hc hn μ ν
  have hb : n ≤ b := (show n ≤ n^2 by
    rw [sq]; exact Nat.le_mul_of_pos_left n (by omega)).trans f.base
  exact ⟨Λ, hΛ, e, v, fun i => (hv i).trans hb, he⟩

end Scale.FullInput

end Cerny
