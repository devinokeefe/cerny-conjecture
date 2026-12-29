module

public import Cerny.KernelSeparated
public import Cerny.KernelSingleton
public import Cerny.PhaseDiffuseRoute

/-! # Ratio four. Distinct evaluations outside a vanishing fraction of the open chart -/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan Pulse Pulse.Sequential
open scoped Classical

universe u

variable {S : Sequence.{u}} {n B d M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {R : Draw ι} {ρ ε : ℝ}

open Filter Real

theorem rare_scale {δ ε : ℝ} {W : ℝ}
    (hn : 1 ≤ (n:ℝ)) (hδ : 0 < δ) (hε : 0 < ε)
    (hl : 64*(log n+1) < (n:ℝ)^(δ/2)) (hb : 20/ε ≤ (n:ℝ)^(δ/2))
    (hd : (d:ℝ) ≤ (n:ℝ)^(1-δ)) (hw : W ≤ ε/4*n) :
    2*(2*d + W + (n:ℝ)*(n:ℝ)^(-δ)) + 2*(2*d*(log n+1)) ≤ ε*n := by
  have hp := zero_lt_one.trans_le hn
  let x := (n:ℝ)^(1-δ/2)
  have hs : (n:ℝ)^(1-δ) ≤ x :=
    rpow_le_rpow_of_exponent_le hn (by linarith only [hδ])
  have ht : (d:ℝ)*(log n+1) ≤ x := by
    have hl' : log n+1 ≤ (n:ℝ)^(δ/2) := by linarith only [log_nonneg hn,hl]
    refine (mul_le_mul hd hl' (by linarith only [log_nonneg hn]) (by positivity)).trans_eq ?_
    rw [← rpow_add hp,show 1-δ+δ/2=1-δ/2 by ring]
  have he : 20*x ≤ ε*n := by
    have hi := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hb)
      (show 0 ≤ x by unfold x; positivity)
    unfold x at *
    rw [mul_comm _ ε,mul_assoc,← rpow_add hp,show δ/2 + (1-δ/2)=1 by ring,
      rpow_one] at hi
    exact hi
  have he' : (n:ℝ)*(n:ℝ)^(-δ) = (n:ℝ)^(1-δ) := by
    rw [sub_eq_add_neg,rpow_add hp,rpow_one]
  linarith only [hw,ht,he,he',hs,hd]

theorem open_singletons (P : CaseASequence S) (r : P.PreTwo) (hj : r.j = 1)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ((wide (S.A i) (chart P i) (r.selector.D i) 1).card:ℝ)
      ≤ ε*S.n i := by
  obtain ⟨h,hh,hu⟩ := exists_between P.D.left_lt
  obtain ⟨δ,hδ,hr⟩ := P.sparse_route hh hu
  have hhalf := half_pos hδ
  filter_upwards [hr,separated P r hj hδ (ε/4) (by positivity),
    Marker.log_eventual S hhalf,Pulse.eventually_power S hhalf (20/ε)] with i hi hw hl hb
  obtain ⟨R,hR,ht⟩ := hi
  have hn := S.real_size_one i
  exact (rare_singletons (r.selector.D i) hn (by positivity) hR ht).trans
    (rare_scale hn hδ he hl hb (powerBudget_le _) hw)

end Cerny.Kernel
