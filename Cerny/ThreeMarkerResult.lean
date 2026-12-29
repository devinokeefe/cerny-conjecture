module

public import Cerny.ThreeMarkerBuild

/-!
# First tree (6)–(9). The finite marker theorem

Each return v has a marker on Y, defined from one common code.
Every passing triple is constant unless it has a clean double.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Finset Stat Diffuse _root_.Cerny.Triple.Tree
open scoped Classical

variable {n K B J : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y Z T B₀ : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' : Fin n → ℝ} {e d : ℝ} {h v w : List ι}
    {m : Code ι}

structure Certified (A : DFA ι (Fin n)) (Y B₀ : Finset (Fin n)) (ρ ρ' : Fin n → ℝ)
    (B J : ℕ) (m : Code ι) : Prop where
  size : m.words.card ≤ (J+1)^(J+J)
  length : ∀ w ∈ m.words, w.length ≤ (J+J+1)*B
  inside : ∀ w ∈ m.words, A.act Y w ⊆ Y
  uniform : ∀ (v : List ι) (T : Finset (Fin n)), T.card = 3 →
    fits ρ' (A.hits Y v T) → (∀ w ∈ m.words, fits ρ (A.hits Y (w++v) T)) →
    (∀ w ∈ m.words, ∀ x ∈ T, ¬doubleAt A Y B₀ (w++v) x) →
    agrees T (m.mark A Y v)

theorem Data.marker (a : Data A Y G ρ ρ' Z B₀ h B K e d)
    (he : 0 ≤ e) (hj : 0 < J)
    (hs : (5*e)^J * (candidates n K).card < 1) :
    ∃ m : Code ι, Certified A Y B₀ ρ ρ' B J m := by
  obtain ⟨m,hM,hm⟩ := construct a he hj hs
  refine ⟨m,hM.size,?_,fun w hw => (hM.image w hw).trans a.inside,?_⟩
  · intro w hw
    apply (hM.length w hw).trans
    rw [Nat.succ_mul]
    have := a.short
    omega
  intro v T ht h₁ h₂ hd
  have hc := floor_test a h₁
  exact (hm v T hc ⟨ht,h₂,hd⟩).agree rfl (.inr hc)

end Cerny.Triple
