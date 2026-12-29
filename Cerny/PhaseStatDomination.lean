module

public import Cerny.PhaseStatProgram
public import Cerny.RecordsDomination

/-!
# S2. Common row domination inside the list game
-/

@[expose] public section

namespace Cerny.Scale.FullInput

open Cerny.Stat

variable {n H b d d₀ : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {B : List ι}
    {Ω : Type} [Fintype Ω] {α δ : ℝ} {p : FiniteLaw Ω} {W : Ω → List ι}
    (f : FullInput A B H b d d₀ α δ p W)

/-- S2.18. Average over the route first. For each linear test the
route can be chosen deterministically while both mixers remain random. -/
theorem comparison [Finite ι] (hc : A.StronglyConnected) (hn : 2 ≤ n) :
    f.program.game.Comparison (4 * b) := by
  intro μ ν
  obtain ⟨Λ, hΛ, e, v, hv, hdom⟩ := f.domination hc hn μ ν
  let X : Draw ι := ⟨(Ω × Λ) × Ω, inferInstance, (p.prod e).prod p,
    fun t => ((W t.1.1 ++ B) ++ (v t.1.2 ++ B)) ++ (W t.2 ++ B)⟩
  refine ⟨X, ⟨?_, ?_⟩, hdom⟩
  · intro i
    apply Finset.Subset.trans (A.act_subset_fullImage _ _)
    change A.fullImage ((_ ++ _) ++ (_ ++ B)) ⊆ A.fullImage B
    exact (A.fullImage_append_subset _ _).trans (A.fullImage_append_subset _ B)
  · intro F
    let test := fun j => p.mean (fun i => p.mean
      (fun k => F (((W i ++ B) ++ (v j ++ B)) ++ (W k ++ B))))
    obtain ⟨j, hj⟩ := e.exists_le_mean test
    refine ⟨[[], v j ++ B], f.allows_probe (f.loss _ ?_), ?_, ?_⟩
    · rw [List.length_append]
      have := f.room
      have := f.selector_length
      have := hv j
      omega
    · exact (f.probe_cost _).trans (by have := hv j; omega)
    · rw [f.probe_mean]
      apply hj.trans_eq
      change e.mean test = ((p.prod e).prod p).mean (fun t =>
        F (((W t.1.1 ++ B) ++ (v t.1.2 ++ B)) ++ (W t.2 ++ B)))
      rw [FiniteLaw.mean_prod, FiniteLaw.mean_prod]
      exact e.mean_comm p (fun j i => p.mean (fun k =>
        F (((W i ++ B) ++ (v j ++ B)) ++ (W k ++ B))))

end Cerny.Scale.FullInput
