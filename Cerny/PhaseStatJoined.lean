module

public import Cerny.PhaseStatCollisions

/-!
# S2. The expected rank after joining the two samples
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat.Trial.Collisions

variable {ι σ : Type*} [DecidableEq σ] {A : DFA ι σ}
    {R : Finset σ} {X Z G : Draw ι} (C : Collisions A R X Z)

/-- S2.8. The two-source inequality before expectation. -/
theorem sample_bound (hx : X.Returns A R) (hg : G.Returns A R) (s : Sample X Z G) :
    (A.act R (X.word s.1.2 ++ (G.word s.2.1 ++ X.word s.2.2.1))).card +
      (A.act R (Z.word s.1.1 ++ ((X.word s.1.2 ++ (G.word s.2.1 ++ X.word s.2.2.1)) ++
        Z.word s.2.2.2))).card ≤
      (A.act R (X.word s.2.2.1 ++ Z.word s.2.2.2)).card +
        (old A R X Z s.1).card +
        (A.hits (missing A R X Z s.1) (G.word s.2.1 ++ X.word s.2.2.1) (C.D s.2.2)).card := by
  let J := old A R X Z s.1
  let E := missing A R X Z s.1
  let a := X.word s.1.2
  let b := X.word s.2.2.1
  let v := Z.word s.2.2.2
  let t := G.word s.2.1 ++ b
  let Y := A.act R b
  have hX : A.act R a ⊆ A.act J a ∪ E := by
    intro x hx'
    by_cases hx'' : x ∈ A.act J a
    · exact Finset.mem_union_left _ hx''
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx', hx''⟩)
  have hY : A.act (A.act R a) t ⊆ Y := by
    rw [show t = G.word s.2.1 ++ b from rfl, A.act_append]
    exact A.act_mono ((A.act_mono (hx s.1.2) _).trans (hg s.2.1)) _
  have htwo := A.two_images _ _ _ _ (C.D s.2.2) _ _ hX hY
  have hhit := A.card_hits_add_card_act_le J (C.D s.2.2) (a ++ t) v
  have hsplit : (Y \ C.D s.2.2).card + (A.act (C.D s.2.2) v).card =
      (A.act Y v).card := C.split _
  rw [A.act_append R (X.word s.1.2), A.act_append R (Z.word s.1.1),
    A.act_append R (X.word s.2.2.1)]
  change (A.act (A.act R a) t).card + (A.act J ((a ++ t) ++ v)).card ≤
    (A.act Y v).card + J.card + (A.hits E t (C.D s.2.2)).card
  omega

/-- S2.9. Upper bound on the expected rank of A G B. The two copies
of the short law have independent coordinates. -/
theorem joined_bound (hx : X.Returns A R) (hg : G.Returns A R) :
    (X.append (G.append X)).imageRank A R +
      ((Z.append X).append (G.append (X.append Z))).imageRank A R ≤
      (X.append Z).imageRank A R + Z.imageRank A R +
      (law X Z G).mean (through A X Z G (missing A R X Z) C.D) := by
  let μ := law X Z G
  let F := fun s : Sample X Z G =>
    ((A.act R (X.word s.1.2 ++ (G.word s.2.1 ++ X.word s.2.2.1))).card : ℝ)
  let Q := fun s : Sample X Z G =>
    ((A.act R (Z.word s.1.1 ++ ((X.word s.1.2 ++
      (G.word s.2.1 ++ X.word s.2.2.1)) ++ Z.word s.2.2.2))).card : ℝ)
  let P := fun s : Sample X Z G =>
    ((A.act R (X.word s.2.2.1 ++ Z.word s.2.2.2)).card : ℝ)
  let W := fun s : Sample X Z G => ((old A R X Z s.1).card : ℝ)
  have h₁ : μ.mean F = (X.append (G.append X)).imageRank A R := by
    simp only [Draw.imageRank, Draw.mean_append]
    simp only [μ, law, F, Draw.mean, FiniteLaw.mean_prod, FiniteLaw.mean_const]
  have h₂ : μ.mean Q = ((Z.append X).append (G.append (X.append Z))).imageRank A R := by
    simp only [Draw.imageRank, Draw.mean_append]
    simp only [μ, law, Q, Draw.mean, FiniteLaw.mean_prod, List.append_assoc]
  have h₃ : μ.mean P = (X.append Z).imageRank A R := by
    simp only [Draw.imageRank, Draw.mean_append]
    simp only [μ, law, P, Draw.mean, FiniteLaw.mean_prod, FiniteLaw.mean_const]
  have h₄ : μ.mean W = Z.imageRank A R := by
    simp only [μ, law, W, old, Draw.imageRank, Draw.mean, FiniteLaw.mean_prod, FiniteLaw.mean_const]
  rw [← h₁, ← h₂, ← h₃, ← h₄]
  change μ.mean F + μ.mean Q ≤ μ.mean P + μ.mean W + μ.mean _
  rw [← FiniteLaw.mean_add, ← FiniteLaw.mean_add, ← FiniteLaw.mean_add]
  apply μ.mean_mono
  intro s
  unfold F Q P W through
  exact_mod_cast C.sample_bound hx hg s

end Cerny.Stat.Trial.Collisions
