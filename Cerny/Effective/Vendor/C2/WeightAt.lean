module

public import Cerny.Main
public import Cerny.Effective.Vendor.C2.PulseAt

/-!
# The base of the list argument at one size (modified copy of PhaseWeightBase)

`Cerny.Weight.base` at one automaton: a diffuse law and a calibration at this size give
`BaseAt` at class exponent `β/2`, with the explicit margin `σ = min δ (min s (z' - z)) / 4`
in place of the `exists_between` choice. The three `eventually_power` inputs become size
hypotheses.
-/

@[expose] public section

namespace Cerny.Effective.Weight

open Cerny Cerny.Weight Cerny.Pulse Cerny.Rowan Stat Diffuse Real

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}

/-- The margin of `base_at`. -/
noncomputable def baseMargin (δ s z z' : ℝ) : ℝ := min δ (min s (z' - z)) / 4

/-- `Cerny.Weight.base` at one size. -/
theorem base_at {B : List ι} {G : Draw ι} {k : ℕ} {β δ b t z z' c s : ℝ}
    (hn : 1 ≤ (n:ℝ)) (hd : 0 < δ) (hbt : b ≤ t) (hz' : z < z') (hc : 0 < c)
    (hs : 0 < s) (g : Law A (A.fullImage B) G k β δ b)
    {X Z : Finset (Fin n)} {u : List ι} {p : Fin n → ℝ}
    (q : Calibration A (A.fullImage B) G X Z u p k c (2 * powerBudget n t)
      ((n:ℝ)^(1-s)) ((n:ℝ)^(1-z')))
    (hr : 1 + 2*(16*(k+1:ℝ)/c*(2+k)) ≤ (n:ℝ)^baseMargin δ s z z')
    (hk : 3 ≤ (n:ℝ)^(β/2)) (hm : 5/c ≤ (n:ℝ)^δ) :
    Cerny.Effective.Pulse.BaseAt A B (β/2) z t (baseMargin δ s z z') := by
  set σ := baseMargin δ s z z' with hσ
  have hσ0 : 0 < σ := by
    rw [hσ, baseMargin]
    exact div_pos (lt_min hd (lt_min hs (sub_pos.mpr hz'))) (by norm_num)
  have hh : 2*σ ≤ min δ (min s (z'-z)) := by
    rw [hσ, baseMargin]
    have := (lt_min hd (lt_min hs (sub_pos.mpr hz'))).le
    linarith
  obtain ⟨ha,hb⟩ := le_min_iff.mp hh
  obtain ⟨hb,he⟩ := le_min_iff.mp hb
  obtain ⟨F,C,V,cl,o⟩ := g.rows u Z _ q.input
  have hp := zero_lt_one.trans_le hn
  have hsmall : 2*(n:ℝ)^(-δ) < c/2 := by
    rw [rpow_neg hp.le, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hc).mp hm]
  refine ⟨X,q.inside,q.omit_bound.trans (rpow_le_rpow_of_exponent_le hn
    (by linarith only [hσ0,hb])), ?_⟩
  intro L hl hv
  have hbt' := powerBudget_mono hn hbt
  apply le_trans _ (total_cost hn hc ha hb he hr hl)
  apply finite_sites q o _ hsmall (class_size hn hk)
  intro v hv'
  refine ⟨(hv v hv').1,?_⟩
  rw [two_mul]
  exact Nat.add_le_add (hv v hv').2 hbt'

/-- `Cerny.Weight.calibration` at one size. The interior price word `w` (a price-`n^{1-ℓ}`
minimizer), its ratio to the chart and its length are inputs at this size; `m`, `J` and `s` are
given with the inequalities that the original obtains from `exists_nat_gt` and
`exists_between`. -/
theorem calibration_at {B w : List ι} {G : Draw ι} {k m J : ℕ} {γ b t ℓ z s α : ℝ}
    (hn1 : 1 < (n:ℝ))
    (g : Rowan.Route A (A.fullImage B) G (powerBudget n b) (powerBudget n (1-γ))
      ((n:ℝ)^(-12:ℝ)))
    (hw : A.PriceMinimizer ((n:ℝ)^(1-ℓ)) w)
    (hratio : |((A.fullImage B).card : ℝ) / A.rank w - k| ≤ 1 / 10)
    (hL : (w.length : ℝ) ≤ (n:ℝ)^(ℓ-2*s))
    (hα : 0 < α) (hY : α * n ≤ (A.fullImage B).card)
    (hs : 0 < s) (hs2 : 2*s < 1) (hγ : 2*s ≤ γ) (hℓ : t + 2*s ≤ ℓ) (hzt : t + z + s ≤ ℓ)
    (hz : z + s ≤ 1) (hbt : b ≤ t)
    (hm : 1 < s * m) (hJ : 1 ≤ J) (hc : 1 / (4*(J:ℝ)) ≤ lower m k / 8)
    (hfloor : 2*((m:ℝ)+7)/α ≤ (n:ℝ)^s) (hM : (m:ℝ)+4 ≤ (n:ℝ)^s)
    (hC : 14 * penalty k (radius J) ≤ (n:ℝ)^s) (hE : 32 * (J:ℝ) * (m+4:ℝ) ≤ (n:ℝ)^s) :
    ∃ X Z u p, Calibration A (A.fullImage B) G X Z u p k (lower m k)
      (2 * powerBudget n t) ((n:ℝ)^(1-s)) ((n:ℝ)^(1-z)) := by
  have hN : (0:ℝ) < n := by linarith
  have hT : (↑(2 * powerBudget n t) : ℝ) ≤ 2 * (n:ℝ)^t := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (powerBudget_le t) (by norm_num)
  have hY' : (((A.fullImage B).card : ℕ) : ℝ) ≤ n :=
    Nat.cast_le.mpr ((A.rank_le_card _).trans_eq (Fintype.card_fin _))
  obtain ⟨hd₁,hρ,h₁,h₂,h₃⟩ := controls (s:=s) (z:=z) hn1.le hJ hγ hs2 hℓ hzt hz hbt hL
    (powerBudget_le b) hT (powerBudget_le (1-γ)) hM hC hE
  exact finite g hJ hc (by positivity : 0 ≤ (n:ℝ)^(1-ℓ)) rfl hratio
    hw.loss_image (by positivity : 0 ≤ (n:ℝ)^(-s))
    (side hN g.positive hY hY' hfloor hα hd₁ hρ g.nonneg)
    (shrink hn1 hm) h₁ h₂ h₃

end Cerny.Effective.Weight
