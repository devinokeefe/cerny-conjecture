module

public import Cerny.S2Factor
public import Cerny.PhaseStatCertificate
public import Cerny.CorrectionClique

/-!
# S2. Full chart on a subsequence of the routed physical data
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny

universe u

variable {S : Sequence.{u}}

namespace Stat

variable {α δ x : ℝ}

/-- The index j is the statistical factor of x / terminal.
The density of the last open plateau is not used in this structure. -/
structure Witness (F : Family S α δ x) (h terminal : ℝ) where
  physical : F.Physical h
  below : h < 3
  P : ℝ
  y : ℝ
  lists : (i : ℕ) → List (List (S.Letter i))
  certificate : Certificate F P y lists
  j : ℕ
  lower : 2 ≤ j
  multiple : x = (j : ℝ) * y
  factor : ℕ
  factor_pos : 1 ≤ factor
  remaining : y = (factor : ℝ) * terminal
  endpoint : x = (↑(j * factor) : ℝ) * terminal
  c : ℝ
  D : ℝ
  coverage : Coverage F j P c D

/-- S2.41. A physical chart with a certificate and fixed price terminal
gives an endpoint factorization and uniform mask bounds. -/
theorem witness_of_certificate {F : Family S α δ x} {P y h C t : ℝ}
    {L : (i : ℕ) → List (List (S.Letter i))} {s : (i : ℕ) → List (S.Letter i)}
    (hf : F.Physical h) (hh : h < 3)
    (z : Certificate F P y L) (hC : 0 ≤ C) (ht : 0 < t)
    (hp : ∀ i, (S.A i).PriceMinimizer (C / (S.n i : ℝ)^2) (s i))
    (hs : S.Subcubic fun i => (s i).length)
    (hr : Tendsto (fun i => ((S.A i).rank (s i) : ℝ) / S.n i) atTop (𝓝 t)) :
    Nonempty (Witness F h t) := by
  obtain ⟨j, c, D, hj, hx, hg⟩ := z.full_chart hf hh
  obtain ⟨ℓ, hℓ, hrest, hend⟩ := z.terminal_factor hx hC ht hp hs hr
  exact ⟨⟨hf, hh, P, y, L, z, j, hj, hx, ℓ, hℓ, hrest, hend, c, D, hg⟩⟩

end Stat

namespace Scale.Routed

open Cerny.Stat

variable {D : S.ProfileDrop} {q : (i : ℕ) → Point (S.Letter i)} {ρ α δ h : ℝ}
    (c : Routed D q ρ)

include c

/-- S2.42. The chosen chart word, both measured losses and access
length are inherited from the original routed sequence. Only a
subsequence is taken. The same witness supports every tolerance. -/
theorem statistical (hα : α < D.x) (hd : 0 < δ) (hl : 2 + 2 * δ ≤ h)
    (hu : h + 2 * δ ≤ D.p) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (F : Family (S.subseq ψ hψ) α δ D.x),
      Nonempty (Witness F h D.profile.terminal) ∧
      ∀ i, (F.chart i).B = (q (ψ i)).B ∧
        (F.chart i).b = 2 * (q (ψ i)).T ∧
        (F.chart i).d = (S.A (ψ i)).activeLoss (q (ψ i)).B (2 * powerBudget (S.n (ψ i)) h) ∧
        (F.chart i).d₀ = (S.A (ψ i)).activeLoss (q (ψ i)).B (q (ψ i)).T := by
  obtain ⟨φ, hφ, F, hf, he⟩ := c.family hα hd hl hu
  obtain ⟨χ, hχ, P, y, L, z⟩ := F.exists_certificate
  let ψ := φ ∘ χ
  have hψ : StrictMono ψ := hφ.comp hχ
  have hh : h < 3 := by linarith only [hu, hd, D.ordered, D.right_lt]
  refine ⟨ψ, hψ, F.subseq χ hχ, ?_, fun i => he (χ i)⟩
  let L' : (i : ℕ) → List (List ((S.subseq ψ hψ).Letter i)) := L
  let W : (i : ℕ) → List ((S.subseq ψ hψ).Letter i) := fun i => D.terminalWord (φ (χ i))
  refine @witness_of_certificate (S.subseq ψ hψ) α δ D.x (F.subseq χ hχ)
    P y h D.C D.profile.terminal L' W (hf.subseq hχ) hh z
    (zero_le_one.trans D.C_ge) (D.profile.terminal_pos D.record) ?_ ?_ ?_
  · intro i
    exact D.terminalPrice (φ (χ i))
  · exact Tendsto.comp D.terminalCost hψ.tendsto_atTop
  · exact D.terminalRank.comp hψ.tendsto_atTop

end Scale.Routed

end Cerny
