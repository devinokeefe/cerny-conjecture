module

public import Cerny.RecordsTripleTerminal
public import Cerny.RecordsTripleNumbers
public import Cerny.PhaseDiffuseRoute
public import Cerny.CaseAPrime
public import Cerny.CaseALargeSupport
public import Cerny.RowanRatioLimit

/-! # Ratio three. The common calibration at a fixed open price. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Stat Diffuse Rowan

universe u

variable {n K B L : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z U : Finset (Fin n)} {G F : Draw ι} {e d r M E : ℝ}
    {b h D w : List ι} {ρ ρ' : Fin n → ℝ}

open Filter Real
open scoped Topology

variable {S : Sequence.{u}} {γ δ a f z t α ℓ ε : ℝ} {m : ℕ}

def Supplied (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D : List ι)
    (a γ d : ℝ) (K : ℕ) (t z ε : ℝ) : Prop :=
  ∃ G ρ ρ' Z U h, ∃ (Ω : Type) (_ : Fintype Ω) (p : FiniteLaw Ω)
    (C : Ω → Finset (Finset (Fin n))),
    Data A Y G ρ ρ' Z U h (powerBudget n a) K ((n:ℝ)^(-γ)) d ∧
    Terminal A Y D ρ ρ' p C (2*powerBudget n t) (ε*n) ((n:ℝ)^(1-z)) ((n:ℝ)^(-γ))

theorem supply
    (g : Route A Y G (powerBudget n f) (powerBudget n (1-δ)) ((n:ℝ)^(-12:ℝ)))
    (ht : thinOn A Y G (powerBudget n δ) ((n:ℝ)^(-δ)))
    (hw : A.PriceMinimizer ((n:ℝ)^(1-ℓ)) w)
    (hn : 1 < (n:ℝ)) (hα : 0 < α)
    (hY : α*n ≤ Y.card) (hr : α*n ≤ A.rank w)
    (hc : |(A.rank w:ℝ) / Y.card - 1/3| ≤ 1/300)
    (hc' : |(Y.card:ℝ) / A.rank w - 3| ≤ 1/10)
    (hγ : 0 < γ) (hg : 2*γ ≤ δ) (hg' : 2*γ ≤ 1)
    (hm : 1 < γ*m) (h₁ : 3 ≤ (n:ℝ)^δ) (h₂ : (m:ℝ)+1 ≤ (n:ℝ)^(a-f))
    (h₃ : 2*((m:ℝ)+7)/α ≤ (n:ℝ)^γ)
    (h₄ : 402*(1+2/α) ≤ (n:ℝ)^(δ-2*γ))
    (hloss : ∀ v : List ι, v.length ≤ powerBudget n a →
      (↑(Y.card - (A.act Y v).card) : ℝ) ≤ (n:ℝ)^(-γ)*n)
    (hcost : 2 * ((n:ℝ)^(1-ℓ) * ((↑(2*powerBudget n t + powerBudget n f):ℝ) +
      w.length + powerBudget n a) + n * (n:ℝ)^(-12:ℝ)) ≤ (n:ℝ)^(1-z))
    (hmiss : 35 * (2*(powerBudget n (1-δ):ℝ) + (n:ℝ)^(1-z)) +
      6*((n:ℝ)^(1-ℓ)*D.length) + 6 * powerBudget n (1-δ) ≤ ε*n) :
    Supplied A Y D a γ (1+2/α) (4*2^(m+1)) t z ε := by
  have hp := zero_lt_one.trans hn
  have hs : thinOn A Y G 3 ((n:ℝ)^(-γ)) := by
    have hb : 3 ≤ powerBudget n δ := Nat.le_floor (by exact_mod_cast h₁)
    intro x hx y hy S hS
    exact (ht x hx y hy S (fun z => (hS z).trans hb)).trans
      (rpow_le_rpow_of_exponent_le hn.le (by linarith only [hγ,hg]))
  have hy : (Y.card:ℝ) ≤ n :=
    Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  have hd := (powerBudget_le (n:=n) (1-δ)).trans
    (rpow_le_rpow_of_exponent_le hn.le (sub_le_sub_left hg 1))
  have hτ := (noise hn.le).trans (one_le_rpow hn.le (sub_nonneg.mpr hg'))
  have hi := Weight.side hp g.positive hY hy h₃ hα hd hτ g.nonneg
  have hsmall := Weight.shrink hn hm
  have hcr : |((A.rank w:ℝ)/Y.card)⁻¹ - 3| ≤ 1/10 := by rw [inv_div]; exact hc'
  have he : 1 ≤ 1+2/α := by linarith only [show 0 < 2/α by positivity]
  obtain ⟨ρ,ρ',Z,U,h,C,ha,hC⟩ := prepare (B:=powerBudget n f)
    (H:=powerBudget n a) (L:=2*powerBudget n t) (D:=D) (m:=m)
    (E:=(n:ℝ)^(1-z)) (M:=ε*n) (ε:=(n:ℝ)^(-γ))
    g hs hw (by positivity) hp (by positivity)
    (rpow_le_one_of_one_le_of_nonpos hn.le (neg_nonpos.mpr hγ.le))
    he (div_mul_cancel₀ _ g.positive.ne') hc hcr
    (sparse_cost hp (by positivity) h₄)
    (fresh_cost hn.le hα hr) (route_cost hp h₂) hloss (by positivity)
    hi hsmall hcost hmiss
  exact ⟨G,ρ,ρ',Z,U,h,G.Ω,G.finite,G.law,C,ha,hC⟩

end Cerny.Triple

