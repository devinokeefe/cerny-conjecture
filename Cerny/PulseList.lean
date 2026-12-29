module

public import Cerny.PulseSweep
public import Cerny.PulsePotential

/-!
# G. Joint membership in a finite list of returned masks

We count sites by their pattern values. The base set X may miss
a small fixed fraction of the common physical chart.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Real Finset

variable {ι : Type*} {n H d : ℕ} {A : DFA ι (Fin n)}
    {B u : List ι} {X : Finset (Fin n)}

def pattern (A : DFA ι (Fin n)) (X : Finset (Fin n)) (L : Finset (List ι)) (x : Fin n) :=
  L.filter fun v => x ∈ A.act X v

theorem eq_pattern {L : Finset (List ι)} {x y : Fin n} :
    pattern A X L x = pattern A X L y ↔
    ∀ v ∈ L, (x ∈ A.act X v ↔ y ∈ A.act X v) := by
  constructor
  · intro he v hv
    have hh := Finset.ext_iff.mp he v
    simpa only [pattern, mem_filter, hv, true_and] using hh
  · intro h
    ext v
    rw [pattern, pattern, mem_filter, mem_filter]
    exact and_congr_right (h v)

def sites (A : DFA ι (Fin n)) (B : List ι) (X : Finset (Fin n))
    (L : Finset (List ι)) (K : ℕ) : Finset (Fin n) := by
  classical
  exact small (A.fullImage B) (pattern A X L) (K+1)

/-- On most sites, membership in all masks leaves more than K possibilities. -/
def Thick (A : DFA ι (Fin n)) (B : List ι) (X : Finset (Fin n)) (T M K : ℕ) : Prop :=
  ∀ L : Finset (List ι), L.card ≤ M → (∀ v ∈ L, IsReturn B v ∧ v.length ≤ T) →
    16 * (sites A B X L K).card ≤ A.rank B

open scoped Classical in
theorem mem_sites {L : Finset (List ι)} {K : ℕ} {x : Fin n} :
    x ∈ sites A B X L K ↔
      x ∈ A.fullImage B ∧ ((A.fullImage B).filter fun y =>
        ∀ v ∈ L, (y ∈ A.act X v ↔ x ∈ A.act X v)).card ≤ K := by
  have he : part (A.fullImage B) (pattern A X L) (pattern A X L x) =
      (A.fullImage B).filter (fun y => ∀ v ∈ L, (y ∈ A.act X v ↔ x ∈ A.act X v)) :=
    filter_congr fun _ _ => eq_pattern
  rw [sites, small, mem_filter, he, Nat.lt_succ_iff]

theorem insert_refines [DecidableEq ι] (L : Finset (List ι)) (v : List ι) (x y : Fin n)
    (he : pattern A X (insert v L) x = pattern A X (insert v L) y) :
    pattern A X L x = pattern A X L y ∧ (x ∈ A.act X v ↔ y ∈ A.act X v) :=
  ⟨eq_pattern.mpr (fun w hw => eq_pattern.mp he w (mem_insert_of_mem hw)),
    eq_pattern.mp he v (mem_insert_self _ _)⟩

end Cerny.Pulse
