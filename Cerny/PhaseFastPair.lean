module

public import Cerny.PhaseFastScale

/-!
# Fast pair mixing, 8. One common law in time n^(2 + η)

A power slack in the loss price is allowed. The proof uses exact
protection only for the short commands that generate each initial fan.
-/

@[expose] public section
noncomputable section

namespace Cerny.FastPair

open Filter Real

universe u

variable {n K : ℕ} {τ ξ η α β : ℝ} {ι : Type u} {A : DFA ι (Fin n)}
    {R : Finset (Fin n)}

theorem priced (hn : 1 < (n : ℝ)) (hτ : 0 < τ) (hτ' : τ ≤ 1/20)
    (hξ : ξ ≤ τ)
    (hp : ∀ v : List ι, v.length ≤ powerBudget n (2 + 3*τ) →
      (R.card : ℝ) - (A.act R v).card ≤ (n : ℝ)^(-2 + ξ/4) * v.length) :
    A.Protected R (powerBudget n (1 + τ)) ∧
      ∀ v : List ι, v.length ≤ powerBudget n (2 + 3*τ) →
        R.card - (A.act R v).card ≤ cutoff n := by
  have hn' := zero_lt_one.trans hn
  constructor
  · intro v hv
    have hc : powerBudget n (1 + τ) ≤ powerBudget n (2 + 3*τ) :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hτ]))
    have hm := (hp v (hv.trans hc)).trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hv).trans (Nat.floor_le (by positivity))) (by positivity))
    rw [← Real.rpow_add hn'] at hm
    have hl := hm.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hn
      (by linarith only [hτ', hξ] : -2 + ξ/4 + (1 + τ) < 0)).trans_eq (Real.rpow_zero _))
    apply (A.card_act_eq_iff _ _).mp
    apply le_antisymm (A.card_act_le _ _)
    by_contra! hlt
    have h : ((A.act R v).card : ℝ) + 1 ≤ R.card := by
      exact_mod_cast (show (A.act R v).card + 1 ≤ R.card from hlt)
    linarith only [h, hl]
  intro v hv
  apply Nat.le_floor
  rw [Nat.cast_sub (A.card_act_le _ _)]
  apply (hp v hv).trans
  apply (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr hv).trans (Nat.floor_le (by positivity))) (by positivity)).trans
  rw [← Real.rpow_add hn']
  exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hτ', hξ])

/-- FP8.1. Finite assembly from the fan family and one-point route mixer. -/
theorem assemble (hn : 2 ≤ n) (hc : A.StronglyConnected)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/20) (hξ : 0 < ξ) (hξ' : ξ ≤ τ)
    (hr : n ≤ R.card * K) (hK : 0 < K)
    (hfan : ∀ x y, x ≠ y → A.FanAt x y R (Fan.size n ξ) (powerBudget n (1 + τ)))
    (hp : A.Protected R (powerBudget n (1 + τ)))
    (hl : ∀ v : List ι, v.length ≤ powerBudget n (2 + 3*τ) →
      R.card - (A.act R v).card ≤ cutoff n)
    (hbig : 3 ≤ (n : ℝ)^τ)
    (hg : exp 1 * (↑(6 * K^2 : ℕ) : ℝ) ≤ (n : ℝ)^(ξ/2))
    (hroute : 13 * Nat.clog 2 n * n^2 ≤ powerBudget n (2 + τ)) :
    ∃ F : Stat.Draw ι, (∀ i, (F.word i).length ≤ powerBudget n (2 + 3*τ)) ∧
      SparseLaw A F.law F.word (powerBudget n (ξ/4)) ((n : ℝ)^(-(ξ/4))) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn₀ := zero_lt_one.trans_le hn'
  have hR : Fintype.card (Fin n) ≤ R.card * K := by simpa using hr
  have hR₀ : R.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hr
    omega
  have hF : Fintype.card (Fin n) ≤ powerBudget n (1 + τ) := by
    rw [Fintype.card_fin]
    apply Nat.le_floor
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn'
      (by linarith only [hτ] : (1:ℝ) ≤ 1 + τ)
  obtain ⟨P, hP⟩ := routes (L := command n τ) hc hR hfan
    (by simp [command]) (fun v hv => hp v (hv.trans hF))
  obtain ⟨Ω, hΩ, d, W, hW, hm⟩ := Scale.route_mixer hc hn
  have he : (R.card : ℝ) * (n : ℝ)^(-12:ℝ) ≤ 1 := by
    have hcard : (R.card : ℝ) ≤ n := by
      exact_mod_cast (by simpa using Finset.card_le_univ R : R.card ≤ n)
    apply (mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ (n:ℝ)^(-12:ℝ))).trans
    calc
      _ = (n : ℝ)^(1 + (-12:ℝ)) := by rw [Real.rpow_add hn₀, Real.rpow_one]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
  have hc₁ := budget_bound hn' hbig hroute
  obtain ⟨hq, hq', hs⟩ := cutoff_bounds hn' hτ' hξ' hbig
  have m : Margin A R d W ((n : ℝ)^(-12:ℝ)) (cutoff n) K (Fan.size n ξ)
      (rounds n) (command n τ) (powerBudget n (2 + 3*τ)) :=
    ⟨hR₀, hR, hm, he, hl, fun i => (Nat.add_le_add (hW i) le_rfl).trans hc₁,
      hs, hq, by simpa using hq'⟩
  let Z := A.shortMaps (rounds n * command n τ)
  have hz : 0 < Z.card := Finset.card_pos.mpr (A.shortMaps_nonempty _)
  obtain ⟨e, V, hV, hsp⟩ := m.law P hP
    (Z := Z) (fun w hw => A.mem_shortMaps.mpr ⟨w, hw, rfl⟩)
    (fun z hz => A.mem_shortMaps.mp hz) (by positivity) (power_gap hn hK hξ hg hz)
  refine ⟨⟨(↥Z) × Ω, inferInstance, e.prod d, fun i => W i.2 ++ V i.1⟩, ?_, hsp⟩
  intro i
  exact (List.length_append ..).trans_le ((Nat.add_le_add (hW _) (hV _)).trans hc₁)

/-- FP8.2. The local price is needed only through the requested physical
horizon. The same exponent controls price slack, list size and failure. -/
theorem eventually_local (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) :
    ∃ ξ : ℝ, 0 < ξ ∧
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) (A : DFA ι (Fin n)) (R : Finset (Fin n)),
        A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
        α * n ≤ (R.card : ℝ) →
        (∀ v : List ι, v.length ≤ powerBudget n (2 + η) →
          (R.card : ℝ) - (A.act R v).card ≤ (n : ℝ)^(-2 + ξ) * v.length) →
        ∃ F : Stat.Draw ι, (∀ j, (F.word j).length ≤ powerBudget n (2 + η)) ∧
          SparseLaw A F.law F.word (powerBudget n ξ) ((n : ℝ)^(-ξ)) := by
  let τ := min (η / 4) (1/20)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ' : τ ≤ 1/20 := min_le_right _ _
  have hτ'' : 3 * τ ≤ η := by linarith only [show τ ≤ η/4 from min_le_left _ _, hη]
  obtain ⟨K, ξ, hK, hξ, hξ', hfan⟩ := Fan.eventually_fans.{u} hα hβ hτ
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^τ) atTop atTop :=
    (tendsto_rpow_atTop hτ).comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ => (n : ℝ)^(ξ/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hξ)).comp tendsto_natCast_atTop_atTop
  refine ⟨ξ/4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hfan, Scale.eventually_route_short hτ,
    ht.eventually (eventually_ge_atTop 3),
    hx.eventually (eventually_ge_atTop (Real.exp 1 * (↑(6*K^2 : ℕ) : ℝ)))]
    with n hn hf hroute hbig hg
  intro ι A R hc hs hb hr hp
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hbudget : powerBudget n (2 + 3*τ) ≤ powerBudget n (2 + η) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn'.le (by linarith only [hτ'']))
  obtain ⟨hprot, hl⟩ := priced hn' hτ hτ' hξ' (A := A) (R := R)
    (fun v hv => hp v (hv.trans hbudget))
  obtain ⟨hR, fan⟩ := hf ι A R hc hs hb hr hprot
  obtain ⟨F, hF, law⟩ := assemble hn hc hτ hτ' hξ hξ' hR hK fan hprot hl hbig hg hroute
  exact ⟨F, fun j => (hF _).trans hbudget, law⟩

/-- FP8.3. Universal sparse-pair law at any prescribed superquadratic
power for a dense price-controlled set. -/
theorem eventually_sparse (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) :
    ∃ ξ : ℝ, 0 < ξ ∧
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n))
        (R : Finset (Fin n)), A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
        α * n ≤ (R.card : ℝ) →
        (∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤ (n : ℝ)^(-2 + ξ) * v.length) →
        ∃ F : Stat.Draw ι, (∀ j, (F.word j).length ≤ powerBudget n (2 + η)) ∧
          SparseLaw A F.law F.word (powerBudget n ξ) ((n : ℝ)^(-ξ)) := by
  obtain ⟨ξ, hξ, h⟩ := eventually_local.{u} hα hβ hη
  refine ⟨ξ, hξ, ?_⟩
  filter_upwards [h] with n hn
  intro ι _ A R hc hs hb hr hp
  exact hn ι A R hc hs hb hr (fun v _ => hp v)

end Cerny.FastPair
