module

public import Cerny.RecordsTripleSupply

/-! # Ratio three. First-tree inputs for a fixed pre-two selector. -/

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

theorem reference (P : CaseASequence S) (hk : P.D.k = 3)
    {w : (i : ℕ) → List (S.Letter i)}
    (hw : Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 P.D.z)) :
    ∀ᶠ i in atTop,
      let Y := (S.A i).fullImage (P.q i).B
      let r := (S.A i).rank (w i)
      P.D.z/2 * (S.n i:ℝ) ≤ Y.card ∧ P.D.z/2 * (S.n i:ℝ) ≤ r ∧
      |(r:ℝ)/Y.card - 1/3| ≤ 1/300 ∧ |(Y.card:ℝ)/r - 3| ≤ 1/10 := by
  have hD := P.routed.toCommon.chart_density
  have hx := P.D.pos.trans P.D.drop
  have h₁ := First.rank_ratio hw hx hD
  have h₂ := First.ratio_close hD P.D.pos P.D.multiple hw
  have hdz := P.D.pos
  have he : P.D.z / P.D.x = 1/3 := by
    rw [P.D.multiple,hk,Nat.cast_ofNat]
    field_simp
  rw [he] at h₁
  have hh := (h₁.sub_const (1/3)).abs
  rw [sub_self, abs_zero] at hh
  filter_upwards [hD.eventually (lt_mem_nhds ((half_lt_self hdz).trans P.D.drop)),
    hw.eventually (lt_mem_nhds (half_lt_self hdz)),
    hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/300)),h₂] with i hy hr hc hc'
  rw [hk, Nat.cast_ofNat] at hc'
  exact ⟨((lt_div_iff₀ (S.real_size_pos i)).mp hy).le,
    ((lt_div_iff₀ (S.real_size_pos i)).mp hr).le,hc.le,hc'⟩

theorem short_inputs (P : CaseASequence S) (hγ : 0 < γ)
    (ha : γ ≤ a - 2) (hu : 2*γ ≤ P.D.p-a) :
    ∀ᶠ i in atTop, ∀ v : List (S.Letter i), v.length ≤ powerBudget (S.n i) a →
      (↑(((S.A i).fullImage (P.q i).B).card -
        ((S.A i).act ((S.A i).fullImage (P.q i).B) v).card) : ℝ) ≤
          (S.n i:ℝ)^(-γ) * S.n i := by
  filter_upwards [P.routed.toCommon.uniform_loss hγ] with i hi
  intro v hv
  have b := hi a (by linarith only [ha]) (by linarith only [hu,hγ])
  have hl := (S.A i).loss_le_activeLoss (b.toGood.duration.trans b.fits) hv
  rw [← rpow_add_one (S.real_size_pos i).ne']
  exact ((Nat.cast_le.mpr hl).trans b.upper).trans
    (rpow_le_rpow_of_exponent_le (S.real_size_one i) (by linarith only [hu]))

/-- First tree (2)–(5) and singleton retention after the common selector.
The last price may depend on t and z. All power exponents for the tree and
the pair-incidence law are chosen earlier. -/
theorem calibration (P : CaseASequence S) (r : P.PreTwo) (hk : P.D.k = 3) :
    ∃ a γ d : ℝ, ∃ K : ℕ, 2 < a ∧ a < P.D.p ∧ 0 < γ ∧ 0 < d ∧ 0 < K ∧
      ∀ t z : ℝ, P.D.p < t → 0 < z → t+z < 3 → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, Supplied (S.A i) ((S.A i).fullImage (P.q i).B) (r.selector.D i)
          a γ d K t z ε := by
  obtain ⟨a,ha,hp⟩ := exists_between P.D.left_lt
  obtain ⟨f,hf,hf'⟩ := exists_between ha
  obtain ⟨δ,hδ,hroute⟩ := P.sparse_route hf (hf'.trans hp)
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (lt_min (half_pos hδ)
    (lt_min (by norm_num : (0:ℝ) < 1/2)
      (lt_min (sub_pos.mpr ha) (half_pos (sub_pos.mpr hp)))))
  obtain ⟨hg,hg₁,hg₂,hg₃⟩ := show γ < δ/2 ∧ γ < 1/2 ∧ γ < a-2 ∧ γ < (P.D.p-a)/2
    by simpa only [lt_min_iff] using hγ'
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / γ)
  rw [div_lt_iff₀ hγ,mul_comm] at hm
  have hα := half_pos P.D.pos
  refine ⟨a,γ,1+2/(P.D.z/2),4*2^(m+1),ha,hp,hγ,by positivity,by positivity,?_⟩
  intro t z ht hz hzt ε hε
  obtain ⟨ℓ,hℓ,hℓ'⟩ := exists_between (max_lt hzt
    (show 3-r.selector.θ < 3 by linarith only [r.selector.positive]))
  obtain ⟨htz,hD⟩ := max_lt_iff.mp hℓ
  have hl := ht.trans (show t < ℓ by linarith only [htz,hz])
  have hprime : Nat.Prime P.D.k := by rw [hk]; decide
  obtain ⟨w,hw⟩ := S.exists_interior_price ℓ
  obtain ⟨hd,hlength⟩ := (P.prime_last hprime).interior_chart P.D.record
    P.D.left_lt.le le_rfl hl hℓ' hw
  let η := min δ (min z (ℓ-(3-r.selector.θ)))
  have hη : 0 < η := lt_min hδ (lt_min hz (sub_pos.mpr hD))
  have hη' : η ≤ min z (ℓ-(3-r.selector.θ)) := min_le_right _ _
  obtain ⟨hηz,hηD⟩ := le_min_iff.mp hη'
  filter_upwards [hroute,S.size_tendsto.eventually (eventually_gt_atTop 1),
    reference P hk hd, r.selector.length,
    (hlength t ht).eventually (gt_mem_nhds zero_lt_one),
    short_inputs P hγ hg₂.le (by linarith only [hg₃]),
    Pulse.eventually_power S hδ 3,
    Pulse.eventually_power S (sub_pos.mpr hf') ((m:ℝ)+1),
    Pulse.eventually_power S hγ (2*((m:ℝ)+7)/(P.D.z/2)),
    Pulse.eventually_power S (by linarith only [hg] : 0 < δ-2*γ) (402*(1+2/(P.D.z/2))),
    Pulse.eventually_power S (by linarith only [htz] : 0 < ℓ-t-z) 12,
    Pulse.eventually_power S hη (117/ε)]
    with i hr hn href hsel hw' hshort h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨G,g,hthin⟩ := hr
  obtain ⟨hY,hr,hc,hc'⟩ := href
  have hcost : ((w i).length:ℝ) ≤ (S.n i:ℝ)^t := by
    simpa only [one_mul] using
      ((div_lt_iff₀ (rpow_pos_of_pos (S.real_size_pos i) t)).mp hw').le
  have hu := hp.trans ht
  have hH := (powerBudget_le (n:=S.n i) a).trans (rpow_le_rpow_of_exponent_le hn.le hu.le)
  have hB := (powerBudget_le (n:=S.n i) f).trans
    (rpow_le_rpow_of_exponent_le hn.le (hf'.trans hu).le)
  exact supply g hthin (hw i) hn hα hY hr hc hc' hγ
    (by linarith only [hg]) (by linarith only [hg₁]) hm h₁ h₂ h₃ h₄ hshort
    (test_cost hn.le (ha.trans hu) hℓ' h₅ hB hH hcost)
    (omission hn.le hε h₆ (min_le_left ..) hηz hηD hsel)

end Cerny.Triple

