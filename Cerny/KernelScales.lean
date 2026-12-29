module

public import Cerny.RecordsMarkRoom
public import Cerny.CaseALargeSupport

/-! # Evaluations. Uniform margins on the first open chart -/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

open Real Filter
open scoped Topology

variable {d : ℕ} {α β ε : ℝ}

theorem reward (hn : 1 ≤ (n:ℝ)) (hα : 0 < α) (hε : 0 < ε)
    (hbig : 64/ε ≤ (n:ℝ)^α) (hl : 64*(log n+1) < (n:ℝ)^α)
    (hd : (d:ℝ) ≤ (n:ℝ)^(1-4*α))
    (hw : ε*(n:ℝ) < M) :
    2*d*(log n+1) < ((M:ℝ) - 4*(2*d+ε/8*n))*((n:ℝ)^(-α)/4) := by
  have hp := zero_lt_one.trans_le hn
  have hl' : log n+1 ≤ (n:ℝ)^α := by linarith only [hl,log_nonneg hn]
  have h₁ : (d:ℝ)*(log n+1) ≤ (n:ℝ)^(1-3*α) := by
    refine (mul_le_mul hd hl' (by linarith only [log_nonneg hn]) (by positivity)).trans_eq ?_
    rw [← rpow_add hp,show 1-4*α+α = 1-3*α by ring]
  have h₂ : (d:ℝ)*(n:ℝ)^(-α) ≤ (n:ℝ)^(1-3*α) := by
    have hh : (n:ℝ)^(-α) ≤ (n:ℝ)^α :=
      rpow_le_rpow_of_exponent_le hn (by linarith only [hα])
    refine (mul_le_mul hd hh (by positivity) (by positivity)).trans_eq ?_
    rw [← rpow_add hp,show 1-4*α+α = 1-3*α by ring]
  have hh : 64*(n:ℝ)^(1-3*α) ≤ ε * ((n:ℝ)*(n:ℝ)^(-α)) := by
    have h' := (div_le_iff₀ hε).mp
      (hbig.trans (rpow_le_rpow_of_exponent_le hn (show α ≤ 2*α by linarith only [hα])))
    refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (n:ℝ)^(1-3*α))).trans_eq ?_
    rw [mul_comm _ ε, mul_assoc, ← rpow_add hp, show 2*α+(1-3*α) = 1+ -α by ring,
      rpow_add hp,rpow_one]
  linarith only [h₁,h₂,hh,mul_lt_mul_of_pos_right hw (show 0 < (n:ℝ)^(-α) by positivity),
    show 0 ≤ (n:ℝ)^(1-3*α) by positivity]

variable {S : Sequence.{u}}

abbrev chart (P : CaseASequence S) (i : ℕ) := (S.A i).fullImage (P.q i).B

theorem first_stage (P : CaseASequence S) (hα : 0 < α) (hp : 2 + 9*α ≤ P.D.p) :
    ∀ᶠ i in atTop, ∃ d : ℕ, (d:ℝ) ≤ (S.n i:ℝ)^(1-4*α) ∧
      Marker.Stable (S.A i) (chart P i)
        (powerBudget (S.n i) (2+3*α)) ((S.n i:ℝ)^(-α)) ∧
      ∀ v : List (S.Letter i), v.length ≤ 2*powerBudget (S.n i) (2+3*α) →
        (S.A i).rank (P.q i).B -
          ((S.A i).act (chart P i) (v ++ (P.q i).B)).card ≤ d := by
  filter_upwards [P.routed.toCommon.uniform_loss hα, Marker.log_eventual S hα,
    Pulse.eventually_power S hα 3] with i hi hl hh
  have hn := S.real_size_one i
  have hB := hi (2+3*α) (by linarith only [hα]) (by linarith only [hp,hα])
  have hD := hi (2+4*α) (by linarith only [hα]) (by linarith only [hp,hα])
  have hd := hD.upper.trans (rpow_le_rpow_of_exponent_le hn
    (show 1 + (2+4*α) - P.D.p + α ≤ 1-4*α by linarith only [hp]))
  refine ⟨_,hd,Marker.stages _ _ hn hα hl,?_⟩
  intro v hv
  apply (S.A i).loss_le_activeLoss (hD.toGood.duration.trans hD.fits)
  rw [List.length_append]
  have hu := Marker.room_shift (a := α) hn hh
  have hlen := hB.toGood.duration.trans hB.fits
  omega

end Cerny.Kernel
