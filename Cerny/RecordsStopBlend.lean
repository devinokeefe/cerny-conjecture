module

public import Cerny.RecordsStopFirst

/-!
# Subquadratic mixing. Probe laws for a partial product

A weighted mixture records the average law of the proper prefixes.
The terminal law is kept separate until the final probe.
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

def Through (U : Draw ι) (T : ℕ) := ∀ i, (U.word i).length ≤ T

theorem Through.mono (h : Through U k) (hle : k ≤ H) : Through U H :=
  fun i => (h i).trans hle

theorem Through.append (h : Through W L) (g : Through U k) :
    Through (W.append U) (L+k) := by
  rintro ⟨i,j⟩
  change (W.word i ++ U.word j).length ≤ L+k
  rw [List.length_append]
  exact Nat.add_le_add (h i) (g j)

def coinLaw (k : ℕ) : FiniteLaw Bool where
  wt z := if z then (k:ℝ)/(k+1) else 1/(k+1)
  nonneg _ := by split <;> positivity
  sum_eq_one := by
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [← add_div]
    exact div_self (by positivity)

def join (k : ℕ) (U P : Draw ι) : Draw ι where
  Ω := Bool × U.Ω × P.Ω
  finite := inferInstance
  law := (coinLaw k).prod (U.law.prod P.law)
  word i := if i.1 then U.word i.2.1 else P.word i.2.2

theorem Through.join (h : Through U H) (g : Through P H) (k : ℕ) :
    Through (Short.join k U P) H := by
  rintro ⟨a,i,j⟩
  change (if a then U.word i else P.word j).length ≤ H
  split
  · exact h i
  exact g j

theorem mean_join (k : ℕ) (U P : Draw ι) (f : List ι → ℝ) :
    ((k:ℝ)+1) * (join k U P).mean f = k * U.mean f + P.mean f := by
  change ((k:ℝ)+1) * ((coinLaw k).prod (U.law.prod P.law)).mean
    (fun i => f (if i.1 then U.word i.2.1 else P.word i.2.2)) = _
  rw [FiniteLaw.mean_prod, FiniteLaw.mean, Fintype.sum_bool]
  simp only [coinLaw, Bool.false_eq_true, ite_false, ite_true, FiniteLaw.mean_prod,
    FiniteLaw.mean_const, Draw.mean]
  field_simp

def apart (A : DFA ι (Fin n)) (x y : Fin n) (v : List ι) : ℝ :=
  flag (A.evalFrom x v ≠ A.evalFrom y v)

def seen (A : DFA ι (Fin n)) (b : List ι) (x y : Fin n) (v : List ι) : ℝ :=
  apart A x y (v ++ b)

def heavy (A : DFA ι (Fin n)) (b : List ι) (C : ℕ) (x : Fin n) (v : List ι) : ℝ :=
  flag (A.evalFrom x (v ++ b) ∈ Rowan.largeTargets A b C)

def charge (A : DFA ι (Fin n)) (b : List ι) (C : ℕ) (x y : Fin n) (v : List ι) : ℝ :=
  seen A b x y v + heavy A b C x v

theorem charge_nonneg (A : DFA ι (Fin n)) (b : List ι) (C : ℕ)
    (x y : Fin n) (v : List ι) : 0 ≤ charge A b C x y v :=
  add_nonneg (flag_nonneg _) (flag_nonneg _)

@[simp] theorem apart_append (A : DFA ι (Fin n)) (x y : Fin n) (v w : List ι) :
    apart A x y (v ++ w) = apart A (A.evalFrom x v) (A.evalFrom y v) w := by
  simp only [apart,DFA.evalFrom_of_append]

@[simp] theorem seen_append (A : DFA ι (Fin n)) (b : List ι)
    (x y : Fin n) (v w : List ι) :
    seen A b x y (v ++ w) = seen A b (A.evalFrom x v) (A.evalFrom y v) w := by
  simp only [seen,List.append_assoc,apart_append]

@[simp] theorem charge_append (A : DFA ι (Fin n)) (b : List ι) (C : ℕ)
    (x y : Fin n) (v w : List ι) :
    charge A b C x y (v ++ w) = charge A b C (A.evalFrom x v) (A.evalFrom y v) w := by
  simp only [charge,seen_append,heavy,List.append_assoc,DFA.evalFrom_of_append]

end Cerny.Short
