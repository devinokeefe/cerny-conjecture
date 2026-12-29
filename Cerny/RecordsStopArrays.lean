module

public import Cerny.RecordsStopLazy
public import Cerny.RecordsStopEntropy

/-!
# Subquadratic mixing. The insertion game on restricted arrays
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

def arrayLaw (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (d : FiniteLaw Ω)
    (G : Ω → List ι) (h v : List ι) : FiniteLaw (↥Y → Fin n) :=
  d.transport (fun i x => A.evalFrom x.val ((h ++ G i) ++ v))

def distance (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (U : Draw ι) (d : FiniteLaw Ω)
    (G : Ω → List ι) (h u : List ι) : ℝ :=
  U.mean (fun v => (arrayLaw A Y d G h v).lone (arrayLaw A Y d G (h ++ u) v))

theorem distance_congr (Y : Finset (Fin n)) (U : Draw ι) (d : FiniteLaw Ω)
    (G : Ω → List ι) {h h' u u' : List ι}
    (hh : ∀ x, A.evalFrom x h = A.evalFrom x h')
    (hu : ∀ x, A.evalFrom x u = A.evalFrom x u') :
    distance A Y U d G h u = distance A Y U d G h' u' := by
  simp only [distance,arrayLaw,DFA.evalFrom_of_append,hh,hu]

theorem array_lazy (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (d : FiniteLaw Ω)
    (G : Ω → List ι) (q : FiniteLaw I) (V : I → List ι) (h v : List ι) :
    arrayLaw A Y ((FiniteLaw.fairCoin.prod q).prod d) (lazyWords V G) h v =
      (FiniteLaw.fairCoin.prod q).mixture (FiniteLaw.coinChoice (arrayLaw A Y d G h v)
        (fun i => arrayLaw A Y d G (h ++ V i) v)) := by
  apply FiniteLaw.eq_of_wt_eq
  funext t
  simp only [arrayLaw, FiniteLaw.wt_transport, FiniteLaw.mean_prod, FiniteLaw.wt_mixture,
    FiniteLaw.mean_fairCoin, FiniteLaw.coinChoice, lazyWords, ite_true, Bool.false_eq_true,
    ite_false, List.nil_append, List.append_assoc, FiniteLaw.mean_const]

theorem game (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (P : Draw ι) {Ω : Type*} [Fintype Ω] (d : FiniteLaw Ω) (G : Ω → List ι)
    (K L : ℕ) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (p : FiniteLaw Ξ) (H : Ξ → List ι)
      (I : Type) (_ : Fintype I) (q : FiniteLaw I) (U : I → List ι),
      (∀ i, (H i).length ≤ K) ∧ (∀ j, (U j).length ≤ L) ∧
      ∀ (h u : List ι), h.length ≤ K → u.length ≤ L →
        p.mean (fun i => distance A Y P d G (H i) u) ≤
          q.mean (fun j => distance A Y P d G h (U j)) := by
  obtain ⟨Ξ, hΞ, heΞ, H, hH, hrep⟩ := exists_short_menu A K
  obtain ⟨I, hI, heI, U, hU, urep⟩ := exists_short_menu A L
  obtain ⟨p, q, hgame⟩ := Phase.finite_minimax
    (fun i j => distance A Y P d G (H i) (U j))
  refine ⟨Ξ, hΞ, p, H, I, hI, q, U, hH, hU, ?_⟩
  intro h u hh hu
  obtain ⟨i, hi⟩ := hrep h hh
  obtain ⟨j, hj⟩ := urep u hu
  have e₁ (a : Ξ) := distance_congr (A := A) Y P d G (h := H a) (h' := H a) (fun _ => rfl) hj
  have e₂ (b : I) := distance_congr (A := A) Y P d G hi (u := U b) (u' := U b) (fun _ => rfl)
  simp_rw [e₁, e₂]
  exact hgame i j

/-- The suffix and prefix have separate finite laws. The two words cost
at most T even together. The same laws work for every insertion through L. -/
def Insertion (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (P : Draw ι) (T L : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ξ : Type) (_ : Fintype Ξ) (p : FiniteLaw Ξ) (H : Ξ → List ι)
    (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (G : Ω → List ι),
    (∀ i j, (H i).length + L + (G j).length ≤ T) ∧
    ∀ u : List ι, u.length ≤ L →
      p.mean (fun i => distance A Y P d G (H i) u) ≤ ε

end Cerny.Short
