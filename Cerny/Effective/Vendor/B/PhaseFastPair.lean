module

public import Cerny.PhaseFastPair
public import Cerny.Effective.Vendor.B.FanLimit
public import Cerny.Effective.Vendor.B.RecordsRouteTime

/-!
# Fast pair mixing, 8. One common law in time n^(2 + η)

A power slack in the loss price is allowed. The proof uses exact
protection only for the short commands that generate each initial fan.

Modified copy: `eventually_local` and `eventually_sparse` become `local_at` and
`sparse_at`. The fan constants of `Fan.eventually_fans` are those of the modified
copy `fans_at`: the reciprocal `r` (an argument) and the exponent
`costXi (localTau η) r`; the sparse exponent `ξ/4` is named `localXi η r`. The size
conditions of `fans_at`, `route_short_at` and of the `filter_upwards` are hypotheses.
`priced` and `assemble` are used from the original.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.FastPair

open Cerny Cerny.FastPair Cerny.Effective.Fan

open Real

universe u

variable {n K : ℕ} {τ ξ η α β : ℝ}

/-- The fan power slack `τ = min (η/4) (1/20)` of `eventually_local`. -/
def localTau (η : ℝ) : ℝ := min (η / 4) (1/20)

/-- The sparse exponent of `eventually_local`: a quarter of the fan exponent. -/
def localXi (η : ℝ) (r : ℕ) : ℝ := costXi (localTau η) r / 4

/-- FP8.2. The local price is needed only through the requested physical
horizon. The same exponent controls price slack, list size and failure. -/
theorem local_at (hβ : 0 < β) (hη : 0 < η) {r : ℕ} (hK : 0 < r)
    (hd : ∀ n h : ℕ, α * n ≤ (h : ℝ) → n ≤ h * r) (hn : 2 ≤ n)
    (hl : Fan.cost r (Fan.size n (costXi (localTau η) r)) * n ≤
      ⌊(n : ℝ) ^ (1 + localTau η)⌋₊)
    (hs : (n : ℝ) < (9 / 8 : ℝ) ^ Fan.size n (costXi (localTau η) r))
    (hk : (Fan.cut r : ℝ) / β < n)
    (hroute : 13 * Nat.clog 2 n * n^2 ≤ powerBudget n (2 + localTau η))
    (hbig : 3 ≤ (n : ℝ)^(localTau η))
    (hg : exp 1 * (↑(6*r^2 : ℕ) : ℝ) ≤ (n : ℝ)^(costXi (localTau η) r/2)) :
      ∀ (ι : Type u) (A : DFA ι (Fin n)) (R : Finset (Fin n)),
        A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
        α * n ≤ (R.card : ℝ) →
        (∀ v : List ι, v.length ≤ powerBudget n (2 + η) →
          (R.card : ℝ) - (A.act R v).card ≤ (n : ℝ)^(-2 + localXi η r) * v.length) →
        ∃ F : Stat.Draw ι, (∀ j, (F.word j).length ≤ powerBudget n (2 + η)) ∧
          SparseLaw A F.law F.word (powerBudget n (localXi η r))
            ((n : ℝ)^(-(localXi η r))) := by
  set τ := localTau η
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ' : τ ≤ 1/20 := min_le_right _ _
  have hτ'' : 3 * τ ≤ η := by linarith only [show τ ≤ η/4 from min_le_left _ _, hη]
  set ξ := costXi τ r
  have hξ : 0 < ξ := costXi_pos hτ r
  have hξ' : ξ ≤ τ := div_le_self hτ.le (by
    have : (0 : ℝ) ≤ GrowthAt.costExp r := Nat.cast_nonneg _
    linarith)
  have hf := fans_at (α := α) hβ hK hd hl hs hk
  intro ι A R hc hs hb hr hp
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hbudget : powerBudget n (2 + 3*τ) ≤ powerBudget n (2 + η) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn'.le (by linarith only [hτ'']))
  obtain ⟨hprot, hl⟩ := priced hn' hτ hτ' hξ' (A := A) (R := R)
    (fun v hv => hp v (hv.trans hbudget))
  obtain ⟨hR, fan⟩ := hf ι A R hc hs hb hr hprot
  obtain ⟨F, hF, law⟩ := assemble hn hc hτ hτ' hξ hξ' hR hK fan hprot hl hbig hg hroute
  exact ⟨F, fun j => (hF _).trans hbudget, law⟩

/-- FP8.3. Universal sparse-pair law at any prescribed superquadratic
power for a dense price-controlled set. -/
theorem sparse_at (hβ : 0 < β) (hη : 0 < η) {r : ℕ} (hK : 0 < r)
    (hd : ∀ n h : ℕ, α * n ≤ (h : ℝ) → n ≤ h * r) (hn : 2 ≤ n)
    (hl : Fan.cost r (Fan.size n (costXi (localTau η) r)) * n ≤
      ⌊(n : ℝ) ^ (1 + localTau η)⌋₊)
    (hs : (n : ℝ) < (9 / 8 : ℝ) ^ Fan.size n (costXi (localTau η) r))
    (hk : (Fan.cut r : ℝ) / β < n)
    (hroute : 13 * Nat.clog 2 n * n^2 ≤ powerBudget n (2 + localTau η))
    (hbig : 3 ≤ (n : ℝ)^(localTau η))
    (hg : exp 1 * (↑(6*r^2 : ℕ) : ℝ) ≤ (n : ℝ)^(costXi (localTau η) r/2)) :
      ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n))
        (R : Finset (Fin n)), A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
        α * n ≤ (R.card : ℝ) →
        (∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤
          (n : ℝ)^(-2 + localXi η r) * v.length) →
        ∃ F : Stat.Draw ι, (∀ j, (F.word j).length ≤ powerBudget n (2 + η)) ∧
          SparseLaw A F.law F.word (powerBudget n (localXi η r))
            ((n : ℝ)^(-(localXi η r))) := by
  have h := local_at.{u} hβ hη hK hd hn hl hs hk hroute hbig hg
  intro ι _ A R hc hs hb hr hp
  exact h ι A R hc hs hb hr (fun v _ => hp v)

end Cerny.Effective.FastPair
