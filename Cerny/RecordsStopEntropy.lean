module

public import Cerny.RecordsStopReading
public import Cerny.CaseAOrdered
public import Cerny.PulseCode

/-!
# Subquadratic mixing. A uniform entropy cap after one public suffix

The public probes depend on the rank and ordered-count budgets only.
The independent terminal draw U is the same for every prior.
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

variable {T Z : ℕ} {ε D : ℝ}

def EntropyCap (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (T : ℕ)
    (U : Draw ι) (M : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (d : FiniteLaw Ω) (f : Ω → List ι),
    (∀ i, (f i).length ≤ T) → U.mean (fun v => (d.transport
      (fun i (x : ↥Y) => A.evalFrom x.val (f i ++ v))).entropy) ≤ M

theorem Balance.cap (h : Balance A b C k U P) (hu : Through U H) (hp : Through P H)
    (hk : 0 < k) (hC : k ≤ n*C) (he : 0 ≤ ε)
    (hsize : (n:ℝ)^2 * Real.exp (-ε*N) < 1)
    (hfit : T+H ≤ Z)
    (hl : ∀ v : List ι, v.length ≤ Z →
      (↑(A.rank b - (A.act (A.fullImage b) (v ++ b)).card):ℝ) ≤ D) :
    EntropyCap A (A.fullImage b) T U
      (N * Real.log ((A.orderedReturns b Z).card:ℝ) + 2 +
        4*(n*(16*n*C*ε/k) + (n/(C:ℝ) + D))*Real.log (n+1 : ℝ)) := by
  classical
  have hc : 0 < C := by by_contra! hh; rw [show C=0 by omega,mul_zero] at hC; omega
  obtain ⟨V,hV,hread⟩ := h.probes hu hp hk hC hsize
  let pad (w : List ι) := if w.length ≤ T then w else []
  have hpad (w : List ι) : (pad w).length ≤ T := by
    unfold pad
    split
    · assumption
    exact Nat.zero_le _
  let κ := Fin N → ↥(A.orderedReturns b Z)
  let code (w : List ι) : κ := fun j =>
    ⟨fun x => A.evalFrom x.val ((pad w ++ V j) ++ b),
      (A.mem_orderedReturns b).mpr ⟨pad w ++ V j,by
        rw [List.length_append]
        exact (Nat.add_le_add (hpad _) (hV _)).trans hfit,rfl⟩⟩
  have hb (f g : List ι) (hf : f.length ≤ T) (hg : g.length ≤ T) (hh : code f = code g) :
      U.mean (fun v => (((A.fullImage b).filter fun x =>
        A.evalFrom x (f++v) ≠ A.evalFrom x (g++v)).card : ℝ)) ≤
          n*(16*n*C*ε/k) + (n/(C:ℝ) + D) := by
    refine hamming (b:=b) (P:=P) hc ?_ (by positivity) ?_
    · intro i
      apply hl
      rw [List.length_append]
      exact (Nat.add_le_add hf (hp i)).trans hfit
    · intro x hx
      apply hread
      intro j
      have hxy := congrFun (congrArg Subtype.val (congrFun hh j)) ⟨x,hx⟩
      simpa only [code,pad,ite_eq_left hf,ite_eq_left hg,DFA.evalFrom_of_append] using hxy
  intro Ω _ d f hf
  apply (Pulse.code_bound (C:=code) hb d f hf).trans_eq
  simp only [κ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,Real.log_pow]

end Cerny.Short
