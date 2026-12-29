module

public import Cerny.PhaseStatTrial

/-!
# S2. Loss at the two sampled terminal images
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat.Trial

variable {ι σ : Type*} [DecidableEq σ]

structure Collisions (A : DFA ι σ) (R : Finset σ) (X Z : Draw ι) where
  D : Right X Z → Finset σ
  split : ∀ k, (A.act R (X.word k.1) \ D k).card + (A.act (D k) (Z.word k.2)).card =
    (A.act (A.act R (X.word k.1)) (Z.word k.2)).card
  many : ∀ k, 2 * (A.act (D k) (Z.word k.2)).card ≤ (D k).card
  inside : ∀ k, D k ⊆ A.act R (X.word k.1)

theorem exists_collisions (A : DFA ι σ) (R : Finset σ) (X Z : Draw ι) :
    Nonempty (Collisions A R X Z) := by
  classical
  choose D hd hs hm using fun k : Right X Z =>
    A.exists_collision_subset (A.act R (X.word k.1)) (Z.word k.2)
  exact ⟨⟨D, hs, hm, hd⟩⟩

namespace Collisions

variable {A : DFA ι σ} {R : Finset σ} {X Z : Draw ι}
    (C : Collisions A R X Z)

def price : ℝ :=
  (X.law.prod Z.law).mean fun k => (A.act (C.D k) (Z.word k.2)).card

/-- S2.6. Each output in a nonsingleton fibre uses at least two inputs. -/
theorem price_le : C.price + (X.append Z).imageRank A R ≤ X.imageRank A R := by
  change C.price + (X.law.prod Z.law).mean
    (fun k => ((A.act R (X.word k.1 ++ Z.word k.2)).card : ℝ)) ≤ _
  rw [price, ← FiniteLaw.mean_add]
  calc
    _ ≤ (X.law.prod Z.law).mean (fun k => ((A.act R (X.word k.1)).card : ℝ)) := by
      apply FiniteLaw.mean_mono
      intro k
      rw [DFA.act_append]
      have h₁ := C.split k
      have h₂ := C.many k
      have h₃ := Finset.card_sdiff_add_card_eq_card (C.inside k)
      exact_mod_cast (by omega : (A.act (C.D k) (Z.word k.2)).card +
        (A.act (A.act R (X.word k.1)) (Z.word k.2)).card ≤ (A.act R (X.word k.1)).card)
    _ = _ := by simp only [FiniteLaw.mean_prod, FiniteLaw.mean_const, Draw.imageRank, Draw.mean]

/-- S2.7. Count inputs from U through the chosen target set at
the longer budget. -/
theorem hit_bound (G : Draw ι) :
    (law X Z G).mean (through A X Z G (old A R X Z) C.D) +
      (Z.append (G.append (X.append Z))).imageRank A R ≤ Z.imageRank A R + C.price := by
  let μ := law X Z G
  let F := fun s : Sample X Z G =>
    ((A.act R (Z.word s.1.1 ++ ((G.word s.2.1 ++ X.word s.2.2.1) ++ Z.word s.2.2.2))).card : ℝ)
  let P := fun s : Sample X Z G => ((A.act (C.D s.2.2) (Z.word s.2.2.2)).card : ℝ)
  let W := fun s : Sample X Z G => ((old A R X Z s.1).card : ℝ)
  have h₁ : μ.mean F = (Z.append (G.append (X.append Z))).imageRank A R := by
    simp only [Draw.imageRank, Draw.mean_append]
    simp only [μ, law, F, Draw.mean, FiniteLaw.mean_prod, FiniteLaw.mean_const,
      List.append_assoc]
  have h₂ : μ.mean P = C.price := by
    simp only [μ, law, P, price, FiniteLaw.mean_prod, FiniteLaw.mean_const]
  have h₃ : μ.mean W = Z.imageRank A R := by
    simp only [μ, law, W, old, Draw.imageRank, Draw.mean, FiniteLaw.mean_prod, FiniteLaw.mean_const]
  rw [← h₁, ← h₂, ← h₃]
  change μ.mean _ + μ.mean F ≤ μ.mean W + μ.mean P
  rw [← FiniteLaw.mean_add, ← FiniteLaw.mean_add]
  apply μ.mean_mono
  intro s
  unfold through F W P
  rw [A.act_append R]
  unfold old
  exact_mod_cast A.card_hits_add_card_act_le (old A R X Z s.1) (C.D s.2.2)
    (G.word s.2.1 ++ X.word s.2.2.1) (Z.word s.2.2.2)

end Collisions

end Cerny.Stat.Trial
