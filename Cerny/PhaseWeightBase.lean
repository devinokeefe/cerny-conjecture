module

public import Cerny.PhaseWeightSites

/-!
# G. Large classes for every list of returned masks

The exponent of the class size depends only on the diffuse law. In
particular, it is independent of the gap between the list exponent
and the power saving in the terminal test.
-/

@[expose] public section
noncomputable section
namespace Cerny.Weight

open Filter Pulse Stat Diffuse Real

universe u

variable {n k : ℕ} {δ β b s σ z z' t c : ℝ}

theorem total_cost (hn : 1 ≤ (n:ℝ)) (hc : 0 < c) (hd : 2*σ ≤ δ) (hs : 2*σ ≤ s)
    (hz : 2*σ ≤ z'-z) (hr : 1 + 2*(16*(k+1:ℝ)/c*(2+k)) ≤ (n:ℝ)^σ)
    {l : ℕ} (hl : l ≤ powerBudget n z) :
    (n:ℝ)^(1-δ) + 2*(16*(k+1:ℝ)/c*((n:ℝ)^(1-s) + (n:ℝ)^(1-δ) +
      k * ((l:ℝ)*(n:ℝ)^(1-z')))) ≤ (n:ℝ)^(1-σ) := by
  have hp := zero_lt_one.trans_le hn
  let a := (n:ℝ)^(1-2*σ)
  have ha : 0 < a := by unfold a; positivity
  have hb : (n:ℝ)^(1-s) ≤ a := rpow_le_rpow_of_exponent_le hn (by linarith only [hs])
  have he : (n:ℝ)^(1-δ) ≤ a := rpow_le_rpow_of_exponent_le hn (by linarith only [hd])
  have hf : (l:ℝ) * (n:ℝ)^(1-z') ≤ a := by
    apply le_trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hl).trans (powerBudget_le _)) (by positivity))
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hn (by linarith only [hz])
  calc
    _ ≤ a + 2*(16*(k+1:ℝ)/c*(a + a + k*a)) := by gcongr
    _ = (1 + 2*(16*(k+1:ℝ)/c*(2+k)))*a := by ring
    _ ≤ (n:ℝ)^σ * a := mul_le_mul_of_nonneg_right hr ha.le
    _ = _ := by unfold a; rw [← rpow_add hp, show σ + (1-2*σ) = 1-σ by ring]

theorem class_size (hn : 1 ≤ (n:ℝ)) (hr : 3 ≤ (n:ℝ)^(β/2)) :
    2*(powerBudget n (β/2):ℝ) < (n:ℝ)^β := by
  have hp := zero_lt_one.trans_le hn
  calc
    _ ≤ 2*(n:ℝ)^(β/2) := mul_le_mul_of_nonneg_left (powerBudget_le _) (by norm_num)
    _ < (n:ℝ)^(β/2)*(n:ℝ)^(β/2) :=
      mul_lt_mul_of_pos_right ((by norm_num : (2:ℝ)<3).trans_le hr) (by positivity)
    _ = _ := by rw [← rpow_add hp, add_halves]

theorem base {S : Sequence.{u}} (P : CaseASequence S)
    (hβ : 0 < β) (hd : 0 < δ) (_hb : 2 < b) (hb' : b < P.D.p)
    (ht : P.D.p < t) (_hz : 0 < z) (hz' : z < z') (hc : 0 < c) (hs : 0 < s)
    (h : ∀ᶠ i in atTop, ∃ G : Draw (S.Letter i),
      Law (S.A i) ((S.A i).fullImage (P.q i).B) G P.D.k β δ b ∧
      ∃ X Z u p, Calibration (S.A i) ((S.A i).fullImage (P.q i).B) G X Z u p
        P.D.k c (2*powerBudget (S.n i) t) ((S.n i:ℝ)^(1-s)) ((S.n i:ℝ)^(1-z'))) :
    Pulse.Base P (β/2) z t := by
  obtain ⟨σ,hσ,hσ'⟩ := exists_between
    (half_pos (lt_min hd (lt_min hs (sub_pos.mpr hz'))))
  have hh : 2*σ ≤ min δ (min s (z'-z)) := by linarith only [hσ']
  obtain ⟨ha,hb⟩ := le_min_iff.mp hh
  obtain ⟨hb,he⟩ := le_min_iff.mp hb
  refine ⟨σ,hσ,?_⟩
  filter_upwards [h,eventually_power S hσ (1+2*(16*(P.D.k+1:ℝ)/c*(2+P.D.k))),
    eventually_power S (half_pos hβ) 3, eventually_power S hd (5/c)] with i hi hr hk hm
  obtain ⟨G,g,X,Z,u,p,q⟩ := hi
  obtain ⟨F,C,V,cl,o⟩ := g.rows u Z _ q.input
  have hn := S.real_size_one i
  have hp := zero_lt_one.trans_le hn
  have hsmall : 2*(S.n i:ℝ)^(-δ) < c/2 := by
    rw [rpow_neg hp.le, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hc).mp hm]
  refine ⟨X,q.inside,q.omit_bound.trans (rpow_le_rpow_of_exponent_le hn
    (by linarith only [hσ,hb])), ?_⟩
  intro L hl hv
  have hbt := powerBudget_mono hn (hb'.trans ht).le
  apply le_trans _ (total_cost hn hc ha hb he hr hl)
  apply finite_sites q o _ hsmall (class_size hn hk)
  intro v hv'
  refine ⟨(hv v hv').1,?_⟩
  rw [two_mul]
  exact Nat.add_le_add (hv v hv').2 hbt

end Cerny.Weight
