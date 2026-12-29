module

public import Cerny.ThreeMarkerCode

/-!
# First tree (6)–(9). The logical invariant

In the tail, a positive marker implies that all three current labels
are present whenever the request is regular or still pending. In the
head, this implication holds without a pending condition and agreement
holds on all regular or pending requests. Transitions use only tested
nodes whose reference mass passed the prescribed bound.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Tree

open Finset Stat Diffuse
open scoped Classical

variable {n K B J : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y S Z T B₀ C : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' : Fin n → ℝ} {e d : ℝ} {h u v w : List ι}
    {I : Finset (Finset (Fin n))} {m : Code ι} {head : Bool}

structure Tested (A : DFA ι (Fin n)) (Y B₀ : Finset (Fin n)) (ρ : Fin n → ℝ)
    (m : Code ι) (v : List ι) (T : Finset (Fin n)) : Prop where
  three : T.card = 3
  fit : ∀ u ∈ m.words, fits ρ (A.hits Y (u++v) T)
  avoid : ∀ u ∈ m.words, ∀ x ∈ T, ¬doubleAt A Y B₀ (u++v) x

def agrees (T : Finset (Fin n)) (p : Fin n → Prop) : Prop :=
  (∃ x ∈ T, p x) → ∀ y ∈ T, p y

structure Principle (head : Bool) (T : Finset (Fin n))
    (reg risk live : Prop) (p : Fin n → Prop) : Prop where
  sound : (head = true ∨ reg ∨ risk) → (∃ x ∈ T, p x) → live
  lift : reg → live → ∀ x ∈ T, p x
  agree : head = true → (reg ∨ risk) → agrees T p

theorem principle_step {Ω : Type*} {reg risk live : Prop}
    {r a l : Ω → Prop} {p : Fin n → Prop} {q : Ω → Fin n → Prop}
    (hc : ∀ i, Principle head T (r i) (a i) (l i) (q i))
    (hstep : ∀ i, l i → live)
    (hbad : ¬reg → risk → ∀ i, r i ∨ a i)
    (hgood : reg → live → ∃ i, r i ∧ l i)
    (hs : reg → (∃ x ∈ T, p x) → live)
    (ht : reg → live → ∀ x ∈ T, p x) :
    Principle head T reg risk live (fun x => (head = false → p x) ∧ ∃ i, q i x) := by
  have sound : (head = true ∨ reg ∨ risk) →
      (∃ x ∈ T, (head = false → p x) ∧ ∃ i, q i x) → live := by
    rintro h ⟨x,hx,hp,i,hi⟩
    by_cases hu : head = true
    · exact hstep i ((hc i).sound (Or.inl hu) ⟨x,hx,hi⟩)
    by_cases hr : reg
    · exact hs hr ⟨x,hx,hp (by cases head <;> simp_all)⟩
    exact hstep i ((hc i).sound (Or.inr (hbad hr ((h.resolve_left hu).resolve_left hr) i))
      ⟨x,hx,hi⟩)
  have all : reg → live → ∀ x ∈ T, (head = false → p x) ∧ ∃ i, q i x := by
    intro hr hl x hx
    obtain ⟨i,hi,hl'⟩ := hgood hr hl
    exact ⟨fun _ => ht hr hl x hx, i, (hc i).lift hi hl' x hx⟩
  refine ⟨sound,all,?_⟩
  intro hh ha hp
  by_cases hr : reg
  · exact all hr (sound (.inl hh) hp)
  obtain ⟨x,hx,_,i,hi⟩ := hp
  intro y hy
  exact ⟨fun hf => by simp [hh] at hf, i, (hc i).agree hh
    (hbad hr (ha.resolve_left hr) i) ⟨x,hx,hi⟩ y hy⟩

def Ensures (head : Bool) (A : DFA ι (Fin n)) (Y B₀ : Finset (Fin n))
    (ρ : Fin n → ℝ) (K : ℕ) (Z : Finset (Fin n))
    (I : Finset (Finset (Fin n))) (w : List ι) (m : Code ι) : Prop :=
  ∀ (v : List ι) (T : Finset (Fin n)), A.hits Z v T ∈ candidates n K →
    Tested A Y B₀ ρ m v T →
    Principle head T (regular A Y B₀ w (A.hits Z v T)) (A.hits Z v T ∈ I)
      (T ⊆ A.act Y (w++v)) (m.mark A Y v)

end Cerny.Triple.Tree
