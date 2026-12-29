module

public import Cerny.CaseASequence
public import Cerny.S2Result

/-!
# S1 and S2 on one sequence

Choose the observation exponent after the first endpoint is known.
The charts below retain the original access words, both losses,
and the time profile along the very same indices as the masks.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Cerny

universe u

variable {S : Sequence.{u}} {a δ h : ℝ}

structure FirstObservation (A : CaseASequence S) (a δ h : ℝ) where
  below : a < A.D.x
  room : 0 < δ
  lower : 2 + 2 * δ ≤ h
  upper : h + 2 * δ ≤ A.D.p
  F : Stat.Family S a δ A.D.x
  W : Stat.Witness F h A.D.profile.terminal
  same : ∀ i, (F.chart i).B = (A.q i).B ∧
    (F.chart i).b = 2 * (A.q i).T ∧
    (F.chart i).d = (S.A i).activeLoss (A.q i).B (2 * powerBudget (S.n i) h) ∧
    (F.chart i).d₀ = (S.A i).activeLoss (A.q i).B (A.q i).T

theorem CaseASequence.observe (A : CaseASequence S)
    (ha : a < A.D.x) (hd : 0 < δ) (hl : 2 + 2 * δ ≤ h) (hu : h + 2 * δ ≤ A.D.p) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, Nonempty (FirstObservation (A.subseq hφ) a δ h) := by
  obtain ⟨φ, hφ, F, ⟨W⟩, hs⟩ := A.routed.statistical ha hd hl hu
  exact ⟨φ, hφ, ⟨⟨ha, hd, hl, hu, F, W, hs⟩⟩⟩

namespace FirstObservation

variable {A : CaseASequence S} (O : FirstObservation A a δ h)

/-- The radius, price, graph parameters, and fibre cap are fixed
before the index. A single tolerance tends to zero. -/
theorem sparse_charts :
    ∃ (r : ℝ) (e : ℕ → ℝ), 0 < r ∧ Tendsto e atTop (𝓝 0) ∧ (∀ i, 0 < e i) ∧
      ∀ᶠ i in atTop, ∃ M : Stat.Mask (O.F.chart i) O.W.j O.W.P O.W.c O.W.D (e i) (e i),
        ∀ v : List (S.Letter i), (v.length : ℝ) ≤ r * (S.n i : ℝ)^2 →
        (∀ x ∈ (S.A i).fullImage M.z, ∀ y ∈ (S.A i).fullImage M.z, x ≠ y →
          (S.A i).evalFrom x v = (S.A i).evalFrom y v → y ∈ M.neighbors x) ∧
        (∀ y : Fin (S.n i), (((S.A i).fullImage M.z).filter
          (fun x => (S.A i).evalFrom x v = y)).card ≤ O.W.j) := by
  have C := O.W.coverage
  have hp := zero_le_one.trans C.price
  obtain ⟨e, ht, he, hz⟩ := C.diagonal
  refine ⟨_, e, (Stat.Mask.radius_bounds O.W.j hp C.pair).1, ht, he, ?_⟩
  filter_upwards [hz] with i hi
  obtain ⟨hd, ⟨M⟩⟩ := hi
  exact ⟨M, fun v hv => ⟨fun _ hx _ hy =>
    M.clique C.index hp C.pair hd v hv hx hy, M.fibre C.index hp C.pair hd v hv⟩⟩

end FirstObservation

end Cerny
