module

public import Cerny.CaseATreeBounds
public import Cerny.RatioTwoRows
public import Cerny.ThreeMarkerRequest

/-! # Ratio three. Selecting the marker scales before testing suffixes -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Filter Real Pulse
open scoped Classical

universe u

variable {S : Sequence.{u}}

/-- The tree size is fixed before choosing the length and size of the suffix list.
The error allowance uses a larger exponent than the size of that list. -/
theorem tree_scales (P : CaseASequence S) (r : P.PreTwo)
    (hk : P.D.k = 3) (hj : r.j = 1) :
    ∃ a b β γ d c : ℝ, ∃ K J : ℕ, 2 < b ∧ b < P.D.p ∧ 0 < β ∧ 0 < c ∧
      0 < d ∧ 0 < J ∧
      ∀ z t : ℝ, 0 < z → P.D.p < t → t + z < 3 →
        ∃ v : ℝ, ∀ᶠ i in atTop,
          let n := S.n i
          let Y := (S.A i).fullImage (P.q i).B
          let D := r.selector.D i
          let R := powerBudget n β
          Supplied (S.A i) Y D a γ d K t v c ∧
          (5*(n:ℝ)^(-γ))^J * (Tree.candidates n K).card < 1 ∧
          (J+J+2)*powerBudget n a ≤ powerBudget n b ∧
          ∀ l : ℕ, l ≤ powerBudget n z → ∀ x : ℝ,
            (Y.card:ℝ)/3 ≤ c*n/3 + 100*(1+2*(((J+1)^(J+J):ℕ):ℝ))*l*(n:ℝ)^(1-v)
              + n*(3*(n:ℝ)^(-γ) + 2*R*(n:ℝ)^(-γ))
              + d*(Kernel.wide (S.A i) Y D R).card + x → c*n ≤ x := by
  obtain ⟨a,γ,d,K,ha,hp,hγ,hd,hK,h⟩ := calibration P r hk
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  obtain ⟨J,hJ⟩ := exists_nat_gt (((2*K:ℕ):ℝ)/γ)
  rw [div_lt_iff₀ hγ, mul_comm (J:ℝ)] at hJ
  have hJ' : 0 < J := Nat.pos_of_ne_zero fun hu => by
    simp [hu] at hJ
    exact (not_lt_of_ge (by positivity)) hJ
  let c := P.D.z/100
  have hc : 0 < c := div_pos P.D.pos (by norm_num)
  have hβ := half_pos hγ
  refine ⟨a,b,γ/2,γ,d,c,K,J,ha.trans hb,hb',hβ,hc,hd,hJ',?_⟩
  intro z t hz ht hzt
  obtain ⟨v,hv,hv'⟩ := exists_between (show z < 3-t by linarith only [hzt])
  refine ⟨v,?_⟩
  filter_upwards [h t v ht (hz.trans hv) (by linarith only [hv']) c hc,
    Kernel.separated P r hj hβ (c/d) (div_pos hc hd),
    P.routed.toCommon.chart_density.eventually
      (lt_mem_nhds ((half_lt_self P.D.pos).trans P.D.drop)),
    eventually_power S (sub_pos.mpr hJ) (5^J * ((2*K+1:ℕ):ℝ) + 1),
    eventually_power S (sub_pos.mpr hb) ((J+J+2:ℕ):ℝ),
    eventually_power S (sub_pos.mpr hv) (100*(1+2*(((J+1)^(J+J):ℕ):ℝ))/c),
    eventually_power S (sub_pos.mpr (half_lt_self hγ)) (1/c)]
      with i hi hw hy h₁ h₂ h₃ h₄
  have hn := S.real_size_pos i
  have hY : 50*c*(S.n i:ℝ) ≤ ((S.A i).fullImage (P.q i).B).card := by
    rw [show 50*c = P.D.z/2 by unfold c; ring]
    exact ((lt_div_iff₀ hn).mp hy).le
  refine ⟨hi, tree_candidates hn (Tree.card_candidates
    (show 1 ≤ S.n i from by exact_mod_cast S.real_size_one i)) h₁,
    tree_budget hn h₂,?_⟩
  intro l hl x hall
  exact tree_bill (S.real_size_one i) hc hd hl hβ.le le_rfl hY hw h₃ h₄ hall

end Cerny.Triple
