module

public import Cerny.RecordsModelReplay
public import Cerny.RecordsMarkStages
public import Cerny.CaseALargeSupport
public import Cerny.PulseSetup

/-! # Power bounds for the rank loss on a pre-two chart -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Model Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

open Real Filter
open scoped Topology

variable {ξ ζ ρ : ℝ} {S : Sequence.{u}}

theorem pre_bounds (hn : 1 ≤ (n:ℝ))
    (hζ : 0 < ζ) (hh : 40*ζ ≤ ξ)
    (hB : (B:ℝ) ≤ (n:ℝ)^(2-10*ξ))
    (hl : a.length ≤ powerBudget n (2-20*ξ))
    (hd : d*(n:ℝ)^ξ ≤ A.rank a) (hρ : 0 ≤ ρ) (hv : ρ*(n:ℝ)^4 ≤ 1) :
    B ≤ powerBudget n (2-6*ζ) ∧ a.length ≤ powerBudget n (2-6*ζ) ∧
      (d:ℝ) ≤ (n:ℝ)^(1-40*ζ) ∧ ρ*n ≤ 1 := by
  have h₀ := zero_lt_one.trans_le hn
  refine ⟨Nat.le_floor (hB.trans (rpow_le_rpow_of_exponent_le hn (by linarith))),
    hl.trans (powerBudget_mono hn (by linarith)),?_,?_⟩
  · have hy : (A.rank a:ℝ) ≤ n := Nat.cast_le.mpr
      ((A.rank_le_card a).trans_eq (Fintype.card_fin n))
    apply le_trans _ (rpow_le_rpow_of_exponent_le hn
      (show 1-ξ ≤ 1-40*ζ by linarith))
    rw [rpow_sub h₀,rpow_one]
    exact (le_div_iff₀ (by positivity)).mpr (hd.trans hy)
  · apply le_trans _ hv
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide)) hρ

theorem replay_fits (hn : 1 ≤ (n:ℝ)) (hζ : 0 < ζ) (hu : 40*ζ ≤ 1)
    (hg : 80 ≤ (n:ℝ)^(ζ/2))
    (hB : B ≤ powerBudget n (2-6*ζ)) (ha : a.length ≤ powerBudget n (2-6*ζ))
    (hd : (d:ℝ) ≤ (n:ℝ)^(1-40*ζ)) (hρ : ρ*n ≤ 1) (hr : 0 ≤ ρ)
    (hw : w.length ≤ powerBudget n (2-6*ζ)) :
    let k := powerBudget n (5*ζ)
    a.length + k*(B+w.length+a.length) ≤ powerBudget n (2-ζ/2) ∧
    10*(A.rank a*ρ+3*d) ≤ (n:ℝ)^(1-4*ζ) ∧
    2*(n:ℝ) ≤ k*(n:ℝ)^(1-4*ζ) := by
  intro k
  have hn' := zero_lt_one.trans_le hn
  have hlarge (p : ℝ) (hp : ζ/2 ≤ p) : 80 ≤ (n:ℝ)^p :=
    hg.trans (rpow_le_rpow_of_exponent_le hn hp)
  have hpow : (n:ℝ)^(5*ζ) ≥ 2 := by linarith only [hlarge (5*ζ) (by linarith)]
  have hl : (n:ℝ)^(5*ζ) ≤ 2*k := Marker.stage_lower hpow
  refine ⟨?_,?_,?_⟩
  · have hc : B+w.length+a.length ≤ 3*powerBudget n (2-6*ζ) := by omega
    have ht : a.length + k*(B+w.length+a.length) ≤
        (1+3*k)*powerBudget n (2-6*ζ) := by
      rw [add_mul,one_mul,Nat.mul_comm 3 k,Nat.mul_assoc]
      exact Nat.add_le_add ha (Nat.mul_le_mul_left k hc)
    apply ht.trans
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    have hv : 1 + 3*(k:ℝ) ≤ 4*(n:ℝ)^(5*ζ) := by
      have h : (k:ℝ) ≤ (n:ℝ)^(5*ζ) := powerBudget_le _
      linarith only [h,hpow]
    apply le_trans (mul_le_mul hv (powerBudget_le _) (Nat.cast_nonneg _) (by positivity))
    rw [mul_assoc,← rpow_add hn']
    apply Marker.rpow_factor hn'
    linarith only [hlarge ((2-ζ/2)-(5*ζ + (2-6*ζ))) (by linarith)]
  · have hy : (A.rank a:ℝ) ≤ n := Nat.cast_le.mpr
      ((A.rank_le_card a).trans_eq (Fintype.card_fin n))
    have h₀ : (A.rank a:ℝ)*ρ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hy hr).trans (by rw [mul_comm]; exact hρ)
    have h₁ := one_le_rpow hn (show 0 ≤ 1-40*ζ by linarith)
    have h₂ := Marker.rpow_factor hn' (show 80 ≤ (n:ℝ)^((1-4*ζ)-(1-40*ζ)) from
      hlarge _ (by linarith))
    linarith only [h₀,h₁,h₂,hd]
  have hs := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (n:ℝ)^(1-4*ζ))
  rw [← rpow_add hn',show 5*ζ + (1-4*ζ) = 1+ζ by ring,rpow_add hn',rpow_one] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left (hlarge ζ (by linarith)) hn'.le, hn]

end Cerny.Four

