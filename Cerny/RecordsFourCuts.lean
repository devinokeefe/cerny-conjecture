module

public import Cerny.RecordsStopRoute
public import Cerny.PhaseStatRow

/-!
# Pre-two chart. Choosing simultaneous refresh times

A power-saving bound on the probability of visiting V gives a
single trajectory word for which every starting label has fewer than
k visits in t cuts. The deterministic word and each suffix return to X.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

def rare (A : DFA ι (Fin n)) (X : Finset (Fin n)) (G : Draw ι) (δ : ℝ) :=
  X.filter fun y => G.law.prob (fun i => y ∈ A.act X (G.word i)) < 1 - δ

theorem rare_card (g : Route A X G B d ρ) (δ : ℝ) :
    δ * (rare A X G δ).card ≤ d := by
  let T := fun i => A.act X (G.word i)
  let p := occupancy G.law T
  have hp (y : Fin n) : p y ≤ 1 := G.law.prob_le_one _
  have he : ∑ y ∈ X, p y = mass G.law T := by
    rw [← occupancy_sum]
    apply sum_subset (subset_univ _)
    intro y _ hy
    have h (i : G.Ω) : y ∉ T i := fun h => hy (g.returns i h)
    simp only [p, occupancy, FiniteLaw.prob, flag_of_false (h _), FiniteLaw.mean_const]
  have hm : (X.card : ℝ) - d ≤ mass G.law T := by
    apply G.law.le_mean
    intro i
    rw [sub_le_iff_le_add]
    exact_mod_cast (show X.card ≤ (T i).card + d by
      have h := g.loss i
      unfold T
      omega)
  calc
    _ = ∑ _y ∈ rare A X G δ, δ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ rare A X G δ, (1 - p y) := by
      refine sum_le_sum fun y hy => ?_
      have hh : p y < 1 - δ := (mem_filter.mp hy).2
      linarith
    _ ≤ ∑ y ∈ X, (1 - p y) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => sub_nonneg.mpr (hp y)
    _ ≤ _ := by
      rw [sum_sub_distrib, he, sum_const, nsmul_eq_mul, mul_one]
      linarith

def stepCost (A : DFA ι (Fin n)) (V : Finset (Fin n)) (w : List ι)
    (s : Fin n → ℕ) (x : Fin n) :=
  s x + if A.evalFrom x w ∈ V then 1 else 0

theorem choose_next (g : Route A X G B d ρ) (V : Finset (Fin n)) (ha : 1 ≤ a)
    (hp : a * (ρ + (2 * d + (V.card : ℝ)) / X.card) ≤ 1)
    (w : List ι) (s : Fin n → ℕ) :
    ∃ i, ∑ x, a ^ stepCost A V (w ++ G.word i) s x ≤ 2 * ∑ x, a ^ s x := by
  have h0 : 0 ≤ a := zero_le_one.trans ha
  obtain ⟨i,hi⟩ := G.law.exists_le_mean fun j => ∑ x, a ^ stepCost A V (w ++ G.word j) s x
  refine ⟨i,hi.trans ?_⟩
  rw [G.law.mean_sum univ (fun x j => a ^ stepCost A V (w ++ G.word j) s x), mul_sum]
  apply sum_le_sum
  intro x _
  let P := fun j => A.evalFrom (A.evalFrom x w) (G.word j) ∈ V
  have hh : a * G.law.prob P ≤ 1 :=
    (mul_le_mul_of_nonneg_left (g.test _ V) h0).trans hp
  calc
    _ ≤ G.law.mean (fun j => (1 + a * flag (P j)) * a ^ s x) := by
      apply G.law.mean_mono
      intro j
      simp only [P, stepCost, DFA.evalFrom_of_append]
      split
      · rename_i h
        rw [flag_of_true h, mul_one, pow_succ', add_mul, one_mul]
        exact le_add_of_nonneg_left (by positivity)
      · rename_i h
        simp [flag_of_false h]
    _ ≤ _ := by
      rw [G.law.mean_mul, G.law.mean_add, G.law.mean_const, G.law.mul_mean]
      exact mul_le_mul_of_nonneg_right (by unfold FiniteLaw.prob at hh; linarith) (by positivity)

def Short (A : DFA ι (Fin n)) (X : Finset (Fin n)) (B d : ℕ) (w : List ι) : Prop :=
  w.length ≤ B ∧ A.act X w ⊆ X ∧ X.card - (A.act X w).card ≤ d

theorem Short.next {w : List ι} (g : Route A X G B d ρ)
    (h : Short A X (t*B) (t*d) w) (i : G.Ω) :
    Short A X ((t+1)*B) ((t+1)*d) (w ++ G.word i) := by
  obtain ⟨ht,hx,hd⟩ := h
  unfold Short
  rw [List.length_append, DFA.act_append, Nat.succ_mul, Nat.succ_mul]
  refine ⟨Nat.add_le_add ht (g.room i),
    (A.act_mono hx _).trans (g.returns i), ?_⟩
  have hh := (A.loss_subset hx (G.word i)).trans (g.loss i)
  omega

theorem short_nil : Short A X (t*B) (t*d) [] := by simp [Short]

structure Cuts (A : DFA ι (Fin n)) (X : Finset (Fin n)) (G : Draw ι) (B d t : ℕ)
    (a δ : ℝ) (w : List ι) (s : Fin n → ℕ) (v : Fin t → List ι) : Prop where
  whole : Short A X (t*B) (t*d) w
  suff : ∀ j, Short A X (t*B) (t*d) (v j)
  cost : ∑ x, a ^ s x ≤ 2 ^ t * n
  hits : ∀ x ∈ X,
    t * (1 - δ) ≤ s x + ∑ j, G.law.prob
      (fun i => A.evalFrom x w ∈ A.act X (G.word i ++ v j))

end Cerny.Four

