module

public import Cerny.PhaseRowanGame
public import Cerny.PhaseRowanOrbit

/-!
# Rowan. Selecting a bounded set of reliable columns
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Module
open scoped Classical

universe u

variable {n a k : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Ω : Type*} [Fintype Ω]

abbrev Reading (n : ℕ) := (Fin n → ℝ) →ₗ[ℝ] ℝ

def column (A : DFA ι (Fin n)) (v : List ι) (x : Fin n) : Reading n :=
  (LinearMap.proj x).comp (A.pushRow v)

@[simp] theorem column_apply (v : List ι) (x : Fin n) (r : Fin n → ℝ) :
    column A v x r = A.pushRow v r x := rfl

theorem column_basis (M : Set (Reading n)) :
    ∃ J : Finset (Reading n), (↑J : Set (Reading n)) ⊆ M ∧ J.card ≤ n ∧
      ∀ r : Fin n → ℝ, (∀ f ∈ J, f r = 0) → ∀ f ∈ M, f r = 0 := by
  obtain ⟨J, hJ, hcard, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ M
  refine ⟨J, hJ, ?_, ?_⟩
  · rw [hcard]
    apply (Submodule.finrank_le _).trans_eq
    unfold Reading
    rw [finrank_linearMap]
    simp
  intro r hr f hf
  let ev : Reading n →ₗ[ℝ] ℝ := LinearMap.applyₗ r
  have hu : Submodule.span ℝ M ≤ ev.ker := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    exact fun g hg => hr g hg
  exact hu (Submodule.subset_span hf)

variable [Finite ι] {δ : ℝ}

def Reliable (A : DFA ι (Fin n)) (d : FiniteLaw Ω) (Z : Ω → Fin n → ℕ)
    (k : ℕ) (q : FiniteLaw (Words ι a)) (δ : ℝ) : Set (Reading n) :=
  {f | ∃ (v : List ι) (x : Fin n), column A v x = f ∧
    q.mean (fun z => d.prob (fun j => read A (z.val ++ v) (Z j) x ≠ k)) ≤ 2 * δ}

namespace Readout

variable {Y V T : Finset (Fin n)} {p : Fin n → ℝ} {G : Draw ι}
    {C B K : ℕ} {w : List ι} {α b p₀ ρ R : ℝ}
    (z : Readout A Y V p G w T C B k K α b p₀ ρ R)

include z

/-- R4.2. A bounded fibre may be selected separately for each signed
row in the annihilator. The common law remains fixed. -/
theorem reliable_recovery {d : FiniteLaw Ω} {Z : Ω → Fin n → ℕ}
    {q : FiniteLaw (Words ι a)}
    (hp : (readingGame A G w T d Z k).Passes B δ
      (fun t i => live A T (t ++ G.word i ++ w) K) q)
    (r : Fin n → ℝ) (hr : ∀ f ∈ Reliable A d Z k q δ, f r = 0) :
    ∀ t : List ι, A.fullImage t ⊆ Y → ∀ y ∈ Y, y ∉ V → A.pushRow t r y = 0 := by
  obtain ⟨S, hS, hlen, hm⟩ := orbit_readings A r
  obtain ⟨h, _, i, x, hx, hgood⟩ := hp S hS hlen
  obtain ⟨-, hx', hk⟩ := Finset.mem_filter.mp hx
  let t := h ++ G.word i ++ w
  apply z.recovery t x hx' hk r
  have he (g : List ι) (hg : g ∈ S) : A.pushRow (g ++ t) r x = 0 := by
    apply hr (column A (g ++ t) x)
    refine ⟨g ++ t, x, rfl, ?_⟩
    have hu := hgood g hg
    simpa only [readingGame, t, List.append_assoc] using hu
  intro v
  simpa only [zero_mul] using hm t x 0
    (fun g hg => by rw [zero_mul]; exact he g hg) v

end Readout

end Cerny.Rowan
