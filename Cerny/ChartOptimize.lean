module

public import Cerny.ChartHinge

/-!
# Case B, Part 6.4. Optimizing over bounded-cost words

The alphabet may be infinite. Only the finite set of transformations
on the state set is used, with a shortest feasible word for each one.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] (A : DFA α σ)

theorem objective_mono {p : ℝ} (hp : 0 ≤ p) (τ : ℝ) (m : σ → ℝ)
    {u v : List α} (he : ∀ x, A.evalFrom x u = A.evalFrom x v) (hl : u.length ≤ v.length) :
    objective A τ p m u ≤ objective A τ p m v := by
  have hrow : A.pushRow u m = A.pushRow v m := by
    funext y
    simp only [DFA.pushRow_apply, he]
  have hrank : A.rank u = A.rank v := by
    simp only [DFA.rank, DFA.fullImage, DFA.act, he]
  simp only [objective, penalty, hrow, hrank]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hp) (by norm_num))

theorem exists_terminal_min {p C : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ C)
    (τ : ℝ) (m : σ → ℝ) :
    ∃ u : List α, p * u.length ≤ C ∧ ∀ v : List α, p * v.length ≤ C →
      objective A τ p m u ≤ objective A τ p m v := by
  classical
  let I := {f : σ → σ // ∃ u : List α, p * u.length ≤ C ∧ ∀ x, A.evalFrom x u = f x}
  let i₀ : I := ⟨id, [], by simpa using hc, fun x => by simp⟩
  have hw (i : I) : ∃ u : List α, p * u.length ≤ C ∧ (∀ x, A.evalFrom x u = i.val x) ∧
      ∀ v : List α, p * v.length ≤ C → (∀ x, A.evalFrom x v = i.val x) →
      u.length ≤ v.length := by
    have hex : ∃ t : ℕ, ∃ u : List α, u.length = t ∧ p * u.length ≤ C ∧
        ∀ x, A.evalFrom x u = i.val x := by
      obtain ⟨u, hu, heu⟩ := i.property
      exact ⟨u.length, u, rfl, hu, heu⟩
    obtain ⟨u, hu, hc', he⟩ := Nat.find_spec hex
    exact ⟨u, hc', he, fun v hv hev => hu.trans_le (Nat.find_min' hex ⟨v, rfl, hv, hev⟩)⟩
  choose g hg he hl using hw
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => objective A τ p m (g i)) ⟨i₀, Finset.mem_univ _⟩
  refine ⟨g i, hg i, ?_⟩
  intro v hv
  let j : I := ⟨fun x => A.evalFrom x v, v, hv, fun _ => rfl⟩
  exact (hmin j (Finset.mem_univ _)).trans
    (objective_mono A hp τ m (he j) (hl j v hv fun _ => rfl))

end Cerny.Chart
