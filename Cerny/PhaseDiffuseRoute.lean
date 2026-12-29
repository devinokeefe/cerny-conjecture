module

public import Cerny.PhaseDiffuseSequence

/-!
# G22. The common sparse route on a fixed first chart

This construction precedes the choice of any terminal partition. It
does not require growth of the ordered return count.
-/

@[expose] public section
noncomputable section

namespace Cerny.CaseASequence

open Filter Diffuse Stat Rowan

universe u

variable {S : Sequence.{u}} (P : CaseASequence S) {a h : ℝ}

theorem diffuse_setup (ha : 2 < a) (hh : a < h) (hu : h < P.D.p) :
    ∃ δ : ℝ, 0 < δ ∧ h + 19 * δ < P.D.p ∧
      ∀ k : ℕ, 1 ≤ k → ∀ᶠ i in atTop, ∃ G : Draw (S.Letter i),
        Diffuse.Setup (S.A i) (P.q i).B G k a h δ := by
  obtain ⟨ξ, hξ, hs⟩ := sparse_tests P.D ha
  let δ := min ((h-2)/128) (min ((P.D.p-h)/128) (min (1/128) (ξ/32)))
  have hd : 0 < δ := by
    have hz : 0 < h - 2 := sub_pos.mpr (ha.trans hh)
    have hm : 0 < P.D.p - h := sub_pos.mpr hu
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have h₁ : δ ≤ (h-2)/128 := min_le_left _ _
  have h₂ : δ ≤ (P.D.p-h)/128 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : δ ≤ min (1/128) (ξ/32) := (min_le_right _ _).trans (min_le_right _ _)
  have h₄ : 48 * δ ≤ 1 := by linarith only [h₃.trans (min_le_left _ _)]
  have h₅ : 21 * δ ≤ ξ := by linarith only [h₃.trans (min_le_right _ _), hd]
  have h₆ : 0 < 48 * δ := by positivity
  obtain ⟨α, hα, hα'⟩ := exists_between (P.D.pos.trans P.D.drop)
  have hx : Tendsto (fun i => (S.n i:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp S.size_tendsto
  have he : Tendsto (fun i => (S.n i:ℝ)^(h-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hh)).comp S.size_tendsto
  have hc := P.routed.cost (sub_pos.mpr ha)
  rw [show 2 + (a-2) = a by ring] at hc
  refine ⟨δ, hd, by linarith only [h₂, hd], ?_⟩
  intro k hk
  filter_upwards [hs, hc, P.routed.full_input hα' h₆,
    S.grows.eventually (eventually_box hk hd h₄),
    hx.eventually (eventually_ge_atTop (1/α)), he.eventually (eventually_ge_atTop 4)]
    with i hf hc hdata box hx he
  obtain ⟨F, hF, hs⟩ := hf
  obtain ⟨Ω, hΩ, p, W, g⟩ := hdata
  have c := g h (by linarith only [hd,h₁]) (by linarith only [hd,h₂])
  have hn := S.real_size_pos i
  have hpow : ((S.n i:ℝ)^δ)^21 ≤ (S.n i:ℝ)^ξ := by
    rw [← Real.rpow_mul_natCast hn.le, Nat.cast_ofNat, mul_comm δ]
    exact Real.rpow_le_rpow_of_exponent_le (S.real_size_one i) h₅
  have hm : (S.n i:ℝ)/(S.n i:ℝ)^δ ≤ (S.A i).rank (P.q i).B := by
    apply le_trans _ c.dense
    rw [div_le_iff₀ (by positivity)]
    have hαx := (div_le_iff₀ hα).mp hx
    linarith only [mul_le_mul_of_nonneg_right hαx hn.le]
  have hb (j : Ω) := (c.cost j).trans hc
  have ha₀ : HasMixer (S.A i) (powerBudget (S.n i) a) ((S.n i:ℝ)^(-12:ℝ)) :=
    ⟨Ω, hΩ, p, W, fun j => (Nat.le_add_right _ _).trans (hb j), c.mixer⟩
  have hw := (Nat.le_add_left _ _).trans (hb (Classical.choice p.exists_sample))
  have hu : 4 * powerBudget (S.n i) a ≤ powerBudget (S.n i) h := by
    simpa only [show a+(h-a)=h by ring] using Scale.Point.budget_mul (K := 4) hn
      (show ((4:ℕ):ℝ) ≤ (S.n i:ℝ)^(h-a) by simpa using he) a
  have hl (v : List (S.Letter i)) (hv : v.length ≤ powerBudget (S.n i) h) :
      ((S.A i).fullImage (P.q i).B).card -
        ((S.A i).act ((S.A i).fullImage (P.q i).B) v).card ≤ defect (S.n i) δ :=
    (c.loss v (by omega)).trans (Nat.le_floor c.upper)
  obtain ⟨G, hg, ht⟩ := box.mixer hpow (defect_le hn δ) hm ha₀ hw hF hu hl hs
  exact ⟨G, hd, box, hg, ht, hl, by omega⟩

/-- Common route for every fixed first-interval horizon, including
the physical ratio-two application. -/
theorem sparse_route (hh : 2 < h) (hu : h < P.D.p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∃ G : Draw (S.Letter i),
      Route (S.A i) ((S.A i).fullImage (P.q i).B) G
        (powerBudget (S.n i) h) (powerBudget (S.n i) (1-δ)) ((S.n i:ℝ)^(-12:ℝ)) ∧
      thinOn (S.A i) ((S.A i).fullImage (P.q i).B) G (powerBudget (S.n i) δ)
        ((S.n i:ℝ)^(-δ)) := by
  obtain ⟨a, ha, ha'⟩ := exists_between hh
  obtain ⟨δ, hd, _, hz⟩ := P.diffuse_setup ha ha' hu
  refine ⟨δ,hd,?_⟩
  filter_upwards [hz 1 le_rfl] with i hi
  obtain ⟨G,z⟩ := hi
  have hb := z.box
  have h₀ : defect (S.n i) δ ≤ powerBudget (S.n i) (1-δ) :=
    powerBudget_mono hb.n_one (by linarith only [hd] : 1 - 48*δ ≤ 1 - δ)
  have hl : powerBudget (S.n i) δ ≤ slots ((S.n i:ℝ)^δ) := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply (powerBudget_le _).trans
    linarith only [hb.slots_low, hb.xpos]
  have hr : peak ((S.n i:ℝ)^δ) ≤ (S.n i:ℝ)^(-δ) := by
    rw [Real.rpow_neg hb.npos.le, ← one_div]
    exact one_div_le_one_div_of_le hb.xpos (le_self_pow₀ hb.xone (by decide))
  exact ⟨G, ⟨z.route.nonempty, z.route.returns, z.route.room,
    fun j => (z.route.loss j).trans h₀, z.route.mix⟩,
    fun x hx y hy V hv => (z.thin x hx y hy V (fun j => (hv j).trans hl)).trans hr⟩

end Cerny.CaseASequence
