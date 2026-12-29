module

public import Cerny.CorrectionEvidence
public import Cerny.RecordsFamily

/-!
# S2. A full physical image carrying a sparse co-occurrence graph

The command cost excludes the chart selector. The rank-test version
applies to words of arbitrary length. Every word through H passes.
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat

open Cerny.Sparse

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {α δ : ℝ}

/-- A physical word and a single law supporting all of its tests. -/
structure Mask (w : Window A α δ) (j : ℕ) (P c D ε η : ℝ) where
  z : List ι
  short : z.length ≤ powerBudget n (2 + η)
  room : z.length + w.B.length ≤ w.H
  Ω : Type
  finite : Fintype Ω
  law : @FiniteLaw Ω finite
  sets : Ω → Finset (Fin n)
  evidence : letI := finite
             Evidence (A.fullImage z) law sets (1 / (j : ℝ) - ε) c (D * w.d)
  price : letI := finite
          ∀ v : List ι, A.rank w.B - A.rank (z ++ v ++ w.B) ≤ w.d →
            loss A law sets v ≤ 2 * (P / (n : ℝ)^2) * v.length

attribute [instance] Mask.finite

/-- S2.28. A short word meets the rank test. -/
theorem Window.passes (w : Window A α δ) (v : List ι) (h : v.length ≤ 2 * w.H) :
    A.rank w.B - A.rank v ≤ w.d :=
  (Nat.sub_le_sub_left (Finset.card_le_card (A.act_subset_fullImage _ _)) _).trans
    (w.f.loss v h)

namespace Mask

variable {w : Window A α δ} {j : ℕ} {P c D ε η : ℝ}
    (z : Mask w j P c D ε η)

/-- All words on the full horizon remain inside the two-horizon budget. -/
theorem fits (v : List ι) (hv : v.length ≤ w.H) :
    A.rank w.B - A.rank (z.z ++ v ++ w.B) ≤ w.d := by
  apply w.passes
  rw [List.length_append, List.length_append]
  have := z.room
  omega

theorem rank : A.rank w.B - A.rank z.z ≤ w.d := by
  apply w.passes
  have := z.room
  omega

theorem charge (v : List ι) (hv : v.length ≤ w.H) :
    loss A z.law z.sets v ≤ 2 * (P / (n : ℝ)^2) * v.length :=
  z.price v (z.fits v hv)

def neighbors := graph (A.fullImage z.z) z.law z.sets c

theorem degree (x : Fin n) (hx : x ∈ A.fullImage z.z) :
    ((z.neighbors x).card : ℝ) ≤ D * w.d := z.evidence.pairs _ hx

theorem unlisted_price (v : List ι)
    (hv : A.rank w.B - A.rank (z.z ++ v ++ w.B) ≤ w.d) :
    c * (unlisted A (A.fullImage z.z) z.neighbors v).card ≤
      4 * (P / (n : ℝ)^2) * v.length := by
  apply (unlisted_le A (A.fullImage z.z) z.law z.sets c v).trans
  linarith only [z.price v hv]

theorem heavy_price (v : List ι)
    (hv : A.rank w.B - A.rank (z.z ++ v ++ w.B) ≤ w.d) :
    (1 / (j : ℝ) - ε - 1 / ((j : ℝ) + 1)) * (heavy A (A.fullImage z.z) j v).card ≤
      2 * (P / (n : ℝ)^2) * v.length :=
  (z.evidence.heavy_le A j v).trans (z.price v hv)

end Mask

end Cerny.Stat
