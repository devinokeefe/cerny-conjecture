module

public import Cerny.FourCrossLimit

/-! # Ratio four. A pre-two chart priced against a later physical horizon -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Real Filter RankGrowth Stat Rowan
open scoped Topology

universe u

variable {n H m s L h : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {S : Sequence.{u}} {ξ : ℝ}

theorem mixer_ending {ρ : ℝ} {a : List ι} (h : HasMixer A H ρ)
    (ha : a.length ≤ H) :
    ∃ G : Draw ι, Route A (A.fullImage a) G (2*H)
      (A.rank a - A.minRank (3*H)) ρ ∧ ∀ j, ∃ v, G.word j = v ++ a := by
  obtain ⟨Ω,inst,e,W,hl,hm⟩ := h
  refine ⟨⟨Ω,inst,e,fun i => W i ++ a⟩,⟨A.fullImage_nonempty _,
    fun i => (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset (W i) a),
    ?_,?_,hm.suffix a⟩,fun j => ⟨W j,rfl⟩⟩
  · intro i
    change (W i ++ a).length ≤ _
    rw [List.length_append]
    have := hl i
    omega
  intro i
  have ht : (a ++ (W i ++ a)).length ≤ 3*H := by
    simp only [List.length_append]
    have := hl i
    omega
  have hu := A.minRank_le ht
  rw [DFA.rank, DFA.fullImage_append] at hu
  exact Nat.sub_le_sub_left hu _

theorem renew (P : CaseASequence S) (r : P.PreTwo) (hj : r.j = 1) :
    ∃ r' : P.PreTwo, r'.j = 1 ∧ EarlyRank P r' ∧
      ∀ᶠ i in atTop, ∀ j, ∃ v, (r'.first.G i).word j = v ++ r'.first.a i := by
  obtain ⟨ξ,hξ,hξ'⟩ := exists_between (show (0:ℝ) <
      min ((2-r.q)/40) ((P.D.p-2)/40) by
    exact lt_min (div_pos (sub_pos.mpr r.upper) (by norm_num))
      (div_pos (sub_pos.mpr P.D.left_lt) (by norm_num)))
  obtain ⟨hξ₁,hξ₂⟩ := lt_min_iff.mp hξ'
  have hq : r.q < 2-30*ξ := by linarith only [hξ₁,hξ]
  have hp : 2+20*ξ < P.D.p := by linarith only [hξ₂,hξ]
  have hu : ξ ≤ 1/4 := by linarith only [r.below,r.cheap.lower,hq]
  have hx := cross_limit r hj hξ hq hp
  let m := fun i => powerBudget (S.n i) (2-20*ξ)
  choose a ha hmin using fun i => (S.A i).exists_minRank (m i)
  have hm := (r.cheap.mono (by linarith only [r.below,hq,hξ] : r.t ≤ 2-20*ξ)
    (by linarith only [hξ])).mix
  obtain ⟨G,hG⟩ := select_draws (hm.mono fun i hi => mixer_ending hi (ha i))
  have hden : Tendsto (fun i => S.wordDensity i (a i)) atTop (𝓝 r.x) := by
    have hreg := r.interval.regular
      (show r.q < 2-20*ξ by linarith only [hq,hξ]) (by linarith only [hξ])
    exact hreg.tendsto_budget.congr (fun i => by
      change (_:ℝ) / S.n i = ((S.A i).rank (a i):ℝ) / S.n i
      rw [hmin]
      rfl)
  let d := fun i => (S.A i).rank (a i) - (S.A i).minRank (3*m i)
  let f : First S r.x ξ := {
    a := a
    G := G
    B := fun i => 2*m i
    d := d
    ρ := fun i => (S.n i:ℝ)^(-12:ℝ)
    density := hden
    ready := by
      filter_upwards [hG,twice_fits S (show 2-20*ξ < 2-10*ξ by linarith only [hξ]),
        cheap_deficit r.positive hξ hden,hx,
        Pulse.eventually_power S (show 0 < 30*ξ by positivity) 3] with i hi hu hd hs hb
      refine ⟨hi.1,hu,?_,small_error (S.real_size_one i)⟩
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hd
      apply Nat.cast_le.mpr
      apply Nat.le_floor
      unfold d
      rw [hmin, Nat.cast_sub ((S.A i).minRank_antitone (show m i ≤ 3*m i by omega))]
      have hl := Scale.Point.budget_mul (S.real_size_pos i)
        (show ((3:ℕ):ℝ) ≤ (S.n i:ℝ)^(30*ξ) by simpa using hb) (2-20*ξ)
      rw [show 2-20*ξ+30*ξ=2+10*ξ by ring] at hl
      exact (sub_le_sub_left ((S.A i).rankR_antitone hl) _).trans hs
    returns := cheap_returns (r.interval.regular
      (show r.q < 2-ξ by linarith only [hq,hξ]) (by linarith only [hξ])) hden
        (Eventually.of_forall fun i => (ha i).trans (powerBudget_mono (S.real_size_one i)
          (by linarith only [hξ])))
  }
  let r' : P.PreTwo :=
    ⟨⟨⟨r.x,ξ,r.positive,hξ,hu,f⟩,r.j,r.one,r.above,r.last,r.selector,
      f.large_support P.D r.positive hξ hu⟩,r.t,r.q,r.cheap,r.below,r.upper,r.interval,
      Eventually.of_forall ha⟩
  refine ⟨r',hj,?_,hG.mono (fun _ h => h.2)⟩
  refine ⟨2+10*ξ,6*ξ,by linarith only [hξ],by linarith only [hξ,hp],by positivity,?_⟩
  filter_upwards [hx] with i hi
  change ((S.A i).rank (a i):ℝ) ≤ _
  rw [hmin]
  exact sub_le_iff_le_add'.mp hi

end Cerny.Four
