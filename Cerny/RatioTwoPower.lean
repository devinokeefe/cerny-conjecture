module

public import Cerny.RatioTwoFinite
public import Cerny.PhaseDiffuseRoute

/-!
# Physical ratio two. Explicit power savings for the base of amplification
-/

@[expose] public section
noncomputable section

namespace Cerny.RatioTwo

open Real Pulse Weight Stat

variable {n : ℕ} {δ β s σ z w : ℝ}

theorem pair_cap (hn : 1 ≤ (n:ℝ)) (hroom : 2 ≤ (n:ℝ)^(δ-β)) :
    (powerBudget n β:ℝ) * (n:ℝ)^(-δ) ≤ 1/2 := by
  have hp := zero_lt_one.trans_le hn
  calc
    _ ≤ (n:ℝ)^β * (n:ℝ)^(-δ) :=
      mul_le_mul_of_nonneg_right (powerBudget_le _) (by positivity)
    _ = 1 / (n:ℝ)^(δ-β) := by
      rw [← rpow_add hp, show β + -δ = -(δ-β) by ring, rpow_neg hp.le, one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hroom

theorem total_cost (hn : 1 ≤ (n:ℝ)) (hd : 2*σ ≤ δ) (hs : 2*σ ≤ s)
    (hz : 2*σ ≤ w-z) (hroom : 14 ≤ (n:ℝ)^σ)
    {l : ℕ} (hl : l ≤ powerBudget n z) :
    2 * ((n:ℝ)^(1-s) + 4*powerBudget n (1-δ) + 2*l*(n:ℝ)^(1-w)) ≤ (n:ℝ)^(1-σ) := by
  have hp := zero_lt_one.trans_le hn
  have ha : (n:ℝ)^(1-s) ≤ (n:ℝ)^(1-2*σ) :=
    rpow_le_rpow_of_exponent_le hn (by linarith only [hs])
  have hb : (powerBudget n (1-δ):ℝ) ≤ (n:ℝ)^(1-2*σ) :=
    (powerBudget_le _).trans (rpow_le_rpow_of_exponent_le hn (by linarith only [hd]))
  have hc : (l:ℝ) * (n:ℝ)^(1-w) ≤ (n:ℝ)^(1-2*σ) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hl).trans (powerBudget_le _)) (by positivity))
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hn (by linarith only [hz])
  calc
    _ ≤ 14 * (n:ℝ)^(1-2*σ) := by linarith only [ha,hb,hc]
    _ ≤ (n:ℝ)^σ * (n:ℝ)^(1-2*σ) :=
      mul_le_mul_of_nonneg_right hroom (by positivity)
    _ = _ := by rw [← rpow_add hp, show σ + (1-2*σ) = 1-σ by ring]

variable {ι : Type*} {A : DFA ι (Fin n)} {B u : List ι} {X Z : Finset (Fin n)}
    {p : Fin n → ℝ} {c : ℝ} {T H : ℕ} {G : Draw ι}

theorem under_budget
    (hn : 1 ≤ (n:ℝ)) (hσ : 0 < σ) (hd : 2*σ ≤ δ) (hs : 2*σ ≤ s)
    (hz : 2*σ ≤ w-z) (hroom : 14 ≤ (n:ℝ)^σ) (hc : 2 ≤ (n:ℝ)^(δ-β))
    (q : Calibration A (A.fullImage B) G X Z u p 2 c T ((n:ℝ)^(1-s)) ((n:ℝ)^(1-w)))
    (g : Rowan.Route A (A.fullImage B) G H (powerBudget n (1-δ)) ((n:ℝ)^(-12:ℝ)))
    (ht : Rowan.thinOn A (A.fullImage B) G (powerBudget n δ) ((n:ℝ)^(-δ))) :
    (↑((A.fullImage B \ X).card):ℝ) ≤ (n:ℝ)^(1-σ) ∧
    ∀ L : Finset (List ι), L.card ≤ powerBudget n z →
      (∀ v ∈ L, IsReturn B v ∧ v.length ≤ T) →
      ((sites A B X L (powerBudget n β)).card:ℝ) ≤ (n:ℝ)^(1-σ) := by
  have hh : 2 ≤ powerBudget n δ := by
    apply Nat.le_floor
    have hle : (n:ℝ)^σ ≤ (n:ℝ)^δ :=
      rpow_le_rpow_of_exponent_le hn (by linarith only [hd,hσ])
    exact le_trans (by norm_num) (hroom.trans hle)
  refine ⟨q.omit_bound.trans (rpow_le_rpow_of_exponent_le hn
    (by linarith only [hσ,hs])), ?_⟩
  intro L hl hv
  have hp := zero_lt_one.trans_le hn
  exact (finite_sites q g
    (fun x hx y hy V hV => ht x hx y hy V (fun j => (hV j).trans hh))
    (by positivity) (pair_cap hn hc) hv).trans (total_cost hn hd hs hz hroom hl)

end Cerny.RatioTwo
