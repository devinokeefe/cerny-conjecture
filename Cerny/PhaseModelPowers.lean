module

public import Cerny.RecordsStopProbe

/-! # Independent tuples. The first sample and permutations of samples -/

@[expose] public section
noncomputable section

namespace Cerny.FiniteLaw

variable {Ω : Type*} [Fintype Ω] (d : FiniteLaw Ω)

abbrev powers (k : ℕ) := Short.Probe.copies d k

theorem mean_cons (k : ℕ) (f : (Fin (k+1) → Ω) → ℝ) :
    (d.powers (k+1)).mean f =
      d.mean (fun j => (d.powers k).mean (fun v => f (Fin.cons j v))) := by
  let e : Ω × (Fin k → Ω) ≃ (Fin (k+1) → Ω) := Fin.consEquiv (fun _ => Ω)
  rw [← d.mean_prod (d.powers k) (fun s : Ω × (Fin k → Ω) => f (Fin.cons s.1 s.2))]
  symm
  apply Fintype.sum_equiv e
  rintro ⟨j,v⟩
  change (d.wt j * ∏ i, d.wt (v i)) * f (e (j,v)) =
    (∏ i, d.wt ((Fin.cons j v : Fin (k+1) → Ω) i)) * f (e (j,v))
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem mean_perm (k : ℕ) (f : (Fin k → Ω) → ℝ) (π : Equiv.Perm (Fin k)) :
    (d.powers k).mean (fun v => f (v ∘ π)) = (d.powers k).mean f := by
  apply Fintype.sum_equiv (π.symm.arrowCongr (Equiv.refl Ω))
  intro v
  change (∏ i, d.wt (v i)) * f (v ∘ π) = (∏ i, d.wt (v (π i))) * f (v ∘ π)
  rw [Equiv.prod_comp π (fun i => d.wt (v i))]

end Cerny.FiniteLaw
