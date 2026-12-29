module

public import Cerny.RecordsModelFrame
public import Cerny.ChartBad

/-!
# Success probabilities. Retaining either side of the insertion

Event comparisons keep the observed order of Y. Both observation
games use the same suffix after the common insertion.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

open Chart

variable {C α : ℝ}

theorem compare {I J : Type*} [Fintype I] [Fintype J] (d : FiniteLaw I)
    (F G : I → J) (P : J → Prop) :
    d.prob (fun i => P (F i)) ≤ (d.transport G).lone (d.transport F) +
      d.prob (fun i => P (G i)) := by
  have he : (d.transport F).prob P = d.prob (fun i => P (F i)) :=
    d.mean_transport F (fun j => flag (P j))
  have hh : (d.transport G).prob P = d.prob (fun i => P (G i)) :=
    d.mean_transport G (fun j => flag (P j))
  rw [← he, ← hh, FiniteLaw.lone_comm]
  exact prob_compare _ _ _

theorem Insertion.left_event (s : Insertion A Y a L R ε)
    (hh : h.length ≤ 2*n) (hv : v.length ≤ 2*n)
    (P : L.Ω → (↥Y → Fin n) → Prop) :
    L.law.mean (fun i => R.law.prob (fun j => P i (run A Y a L R h i j))) ≤ 2*ε +
    L.law.mean (fun i => R.law.prob (fun j => P i (run A Y a L R v i j))) := by
  have hm := L.law.mean_mono (fun i =>
    compare R.law (run A Y a L R h i) (run A Y a L R [] i) (P i))
  have hm' := L.law.mean_mono (fun i =>
    compare R.law (run A Y a L R [] i) (run A Y a L R v i) (P i))
  rw [L.law.mean_add] at hm hm'
  have hv' := s.left v hv
  simp_rw [FiniteLaw.lone_comm (R.law.transport (run A Y a L R [] _))] at hv'
  linarith only [hm,hm',hv',s.left h hh]

theorem Insertion.right_event (s : Insertion A Y a L R ε)
    (hh : h.length ≤ 2*n) (P : R.Ω → (↥Y → Fin n) → Prop) :
    L.law.mean (fun i => R.law.prob (fun j => P j (run A Y a L R h i j))) ≤ ε +
    L.law.mean (fun i => R.law.prob (fun j => P j (run A Y a L R [] i j))) := by
  have hm := R.law.mean_mono (fun j => compare L.law (fun i => run A Y a L R h i j)
    (fun i => run A Y a L R [] i j) (P j))
  rw [R.law.mean_add] at hm
  unfold FiniteLaw.prob at hm ⊢
  rw [L.law.mean_comm, L.law.mean_comm]
  exact hm.trans (add_le_add (s.right h hh) le_rfl)

end Cerny.Model

