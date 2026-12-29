module

public import Cerny.RecordsFourInput

/-!
# Ratio four. A common lift for two terminal witnesses

Each fixed short prefix admits the cap estimate. Averaging it over
a second independent law supplies a conditional guarantee on that
same suffix. Two such guarantees can be imposed together.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

open Chart

variable {H M : ℕ} {T Y R : Finset (Fin n)} {w u D : List ι}
    {U : Draw ι} {p : Fin n → ℝ} {b p₀ e : ℝ}

theorem jointly {I J : Type} [Fintype I] [Fintype J] (p : FiniteLaw I) (q : FiniteLaw J)
    (E F : I → Prop) (H : I → J → Prop)
    (he : 95/100 ≤ p.prob E) (hf : p.prob (fun i => ¬ F i) ≤ 1/1000)
    (hh : ∀ j, p.prob (fun i => ¬ H i j) ≤ 1/1000) :
    9/10 ≤ p.prob (fun i => E i ∧ F i ∧ 9/10 ≤ q.prob (H i)) := by
  have hl (i : I) :
      flag (E i) - flag (¬ F i) - 10*q.prob (fun j => ¬ H i j) ≤
        flag (E i ∧ F i ∧ 9/10 ≤ q.prob (H i)) := by
    have he₀ := flag_le_one (E i)
    have hf₀ := flag_nonneg (¬ F i)
    have hh₀ := q.prob_nonneg (fun j => ¬ H i j)
    by_cases ei : E i
    · by_cases fi : F i
      · by_cases hi : 9/10 ≤ q.prob (H i)
        · rw [flag_of_true (show E i ∧ F i ∧ 9/10 ≤ q.prob (H i) from ⟨ei,fi,hi⟩)]
          linarith only [he₀,hf₀,hh₀]
        · apply le_trans _ (flag_nonneg _)
          rw [q.prob_not]
          linarith only [he₀,hf₀,not_le.mp hi]
      · apply le_trans _ (flag_nonneg _)
        rw [flag_of_true fi]
        linarith only [he₀,hh₀]
    · apply le_trans _ (flag_nonneg _)
      rw [flag_of_false ei]
      linarith only [hf₀,hh₀]
  apply le_trans _ (p.mean_mono hl)
  have hr : p.mean (fun i => q.prob (fun j => ¬ H i j)) ≤ 1/1000 := by
    unfold FiniteLaw.prob
    rw [p.mean_comm]
    exact q.mean_le hh
  rw [p.mean_sub, p.mean_sub, p.mul_mean]
  unfold FiniteLaw.prob at hf he
  linarith only [he,hf,hr]

theorem tests_of_caps {a : List ι}
    (hG : ∀ i, (G.word i).length ≤ H)
    (hU : ∀ j, (U.word j).length ≤ H)
    (hs : ∀ z ∈ Z, (A.wordFibre (a ++ D) z).card ≤ M)
    (hh : ∀ y, 95/100 ≤ G.law.prob (fun i => A.evalFrom y (G.word i ++ (a ++ D)) ∈ Z))
    (hc : ∀ v : List ι, v.length ≤ 4*H → G.law.prob
      (fun i => ¬ Capped A X (v ++ (G.word i ++ (a ++ D))) Z) ≤ 1/1000) :
    Tests A X U G a D Z H M := by
  refine ⟨hG,hs,fun t ht y => ?_⟩
  apply jointly G.law U.law _ _ (fun i j =>
    Capped A X (U.word j ++ (t ++ (G.word i ++ (a++D)))) Z) (hh y) (hc t (by omega))
  intro j
  simpa only [List.append_assoc] using hc (U.word j ++ t) (by
    rw [List.length_append]
    have := hU j
    omega)

end Cerny.Four

