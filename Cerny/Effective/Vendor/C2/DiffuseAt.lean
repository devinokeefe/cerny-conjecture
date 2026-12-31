module

public import Cerny.Main
public import Cerny.Effective.Vendor.C2.ChartOne

/-!
# The diffuse law at one size (modified copy of PhaseDiffuseRoute, PhaseDiffuseResult and
PhaseDiffuseSequence)

* `diffuseMargin`: the explicit margin `δ` of `Cerny.CaseASequence.diffuse_setup`.
* `box_at`: `Cerny.Diffuse.eventually_box` with its four size conditions explicit.
* `diffuse_setup_at`: `diffuse_setup` at one size; the sparse test law is an input (at one size
  it comes from the explicit sparse-law lemma applied to the terminal word).
* `law_at`: `LargeReturns.diffuse_fixed` at one size, from the count bound at the single margin
  `δ`, as in `single_margin`.
-/

@[expose] public section

namespace Cerny.Effective.Diffuse

open Cerny Cerny.Diffuse Stat Rowan Real

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {q : Scale.Point ι}

/-- The margin of `Cerny.CaseASequence.diffuse_setup` at `(a, h)` with sparse exponent `ξ`. -/
noncomputable def diffuseMargin (h p ξ : ℝ) : ℝ :=
  min ((h - 2) / 128) (min ((p - h) / 128) (min (1 / 128) (ξ / 32)))

theorem diffuseMargin_pos {h p ξ : ℝ} (hh : 2 < h) (hp : h < p) (hξ : 0 < ξ) :
    0 < diffuseMargin h p ξ := by
  unfold diffuseMargin
  have hz : 0 < h - 2 := sub_pos.mpr hh
  have hm : 0 < p - h := sub_pos.mpr hp
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))

/-- `Cerny.Diffuse.eventually_box` at one size. -/
theorem box_at {k : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : 48 * δ ≤ 1)
    (h₁ : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ δ) (h₂ : 128 ≤ (n : ℝ) ^ δ)
    (h₃ : 128 * log n ≤ (n : ℝ) ^ δ) : Box n k ((n : ℝ) ^ δ) := by
  have hp : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' := zero_lt_one.trans_le hp
  refine ⟨hn, hk, h₁, h₂, h₃, ?_⟩
  rw [← Real.rpow_mul_natCast hn'.le, Nat.cast_ofNat]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp
    (show δ * 48 ≤ 1 by linarith only [hu])

/-- `Cerny.CaseASequence.diffuse_setup` at one size. -/
theorem diffuse_setup_at {ρ p ε₀ a h ξ α : ℝ} {k : ℕ}
    (c : Cerny.Effective.Scale.ChartOne A q ρ p ε₀) (hc : A.StronglyConnected) (hn2 : 2 ≤ n)
    (h80 : 80 ≤ (n : ℝ) ^ (ε₀ / 4)) (hε₀ : 0 < ε₀)
    (ha : 2 < a) (hh : a < h) (hu : h < p) (hξ : 0 < ξ) (hk : 1 ≤ k)
    (hε : ε₀ ≤ 48 * diffuseMargin h p ξ) (hεa : ε₀ / 2 ≤ a - 2)
    (F : Draw ι) (hF : ∀ j, (F.word j).length ≤ powerBudget n a)
    (hs : SparseLaw A F.law F.word (powerBudget n ξ) ((n : ℝ) ^ (-ξ)))
    (hα : 0 < α) (hd : α * n ≤ (A.rank q.B : ℝ))
    (hc2 : 2 ≤ (n : ℝ) ^ ((a - 2) / 2))
    (hb₁ : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ diffuseMargin h p ξ)
    (hb₂ : 128 ≤ (n : ℝ) ^ diffuseMargin h p ξ)
    (hb₃ : 128 * log n ≤ (n : ℝ) ^ diffuseMargin h p ξ)
    (hx : 1 / α ≤ (n : ℝ) ^ diffuseMargin h p ξ) (he : 4 ≤ (n : ℝ) ^ (h - a)) :
    ∃ G : Draw ι, Diffuse.Setup A q.B G k a h (diffuseMargin h p ξ) := by
  set δ := diffuseMargin h p ξ with hδ
  have hd0 : 0 < δ := diffuseMargin_pos (ha.trans hh) hu hξ
  have h₁ : δ ≤ (h-2)/128 := min_le_left _ _
  have h₂ : δ ≤ (p-h)/128 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : δ ≤ min (1/128) (ξ/32) := (min_le_right _ _).trans (min_le_right _ _)
  have h₄ : 48 * δ ≤ 1 := by linarith only [h₃.trans (min_le_left _ _)]
  have h₅ : 21 * δ ≤ ξ := by linarith only [h₃.trans (min_le_right _ _), hd0]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hcost : 2 * q.T ≤ powerBudget n a := by
    have := c.cost_of hn1 (η := a - 2) hεa hc2
    rwa [show 2 + (a - 2) = a by ring] at this
  obtain ⟨Ω, hΩ, pl, W, g⟩ := c.full_input_of hc hn2 h80 hε₀ hε hd
  have cc := g h (by linarith only [hd0,h₁]) (by linarith only [hd0,h₂])
  have box := box_at hn2 hk h₄ hb₁ hb₂ hb₃
  have hn : (0 : ℝ) < n := by linarith
  have hpow : ((n:ℝ)^δ)^21 ≤ (n:ℝ)^ξ := by
    rw [← Real.rpow_mul_natCast hn.le, Nat.cast_ofNat, mul_comm δ]
    exact Real.rpow_le_rpow_of_exponent_le hn1 h₅
  have hm : (n:ℝ)/(n:ℝ)^δ ≤ A.rank q.B := by
    apply le_trans _ cc.dense
    rw [div_le_iff₀ (by positivity)]
    have hαx := (div_le_iff₀ hα).mp hx
    linarith only [mul_le_mul_of_nonneg_right hαx hn.le]
  have hb (j : Ω) := (cc.cost j).trans hcost
  have ha₀ : HasMixer A (powerBudget n a) ((n:ℝ)^(-12:ℝ)) :=
    ⟨Ω, hΩ, pl, W, fun j => (Nat.le_add_right _ _).trans (hb j), cc.mixer⟩
  have hw := (Nat.le_add_left _ _).trans (hb (Classical.choice pl.exists_sample))
  have hu4 : 4 * powerBudget n a ≤ powerBudget n h := by
    simpa only [show a+(h-a)=h by ring] using Scale.Point.budget_mul (K := 4) hn
      (show ((4:ℕ):ℝ) ≤ (n:ℝ)^(h-a) by simpa using he) a
  have hl (v : List ι) (hv : v.length ≤ powerBudget n h) :
      (A.fullImage q.B).card - (A.act (A.fullImage q.B) v).card ≤ defect n δ :=
    (cc.loss v (by omega)).trans (Nat.le_floor cc.upper)
  obtain ⟨G, hg, ht⟩ := box.mixer hpow (defect_le hn δ) hm ha₀ hw hF hu4 hl hs
  exact ⟨G, hd0, box, hg, ht, hl, by omega⟩

/-- `LargeReturns.diffuse_fixed` at one size: the count bound at the single margin `δ` turns
the setup into the diffuse law. -/
theorem law_at {G : Draw ι} {k : ℕ} {a h δ : ℝ} (s : Diffuse.Setup A q.B G k a h δ)
    (hg : (n:ℝ)^(1-δ) < Real.log (A.orderedReturns q.B (powerBudget n a)).card) :
    Law A (A.fullImage q.B) G k δ δ (h + 19*δ) := s.law hg

end Cerny.Effective.Diffuse
