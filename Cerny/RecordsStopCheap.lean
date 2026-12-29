module

public import Cerny.RecordsStopResult
public import Cerny.RowanRaw

/-!
# The pre-two chart. Integral density levels from a physical mixer

At a regular price use a minimum-rank word and a physical suffix
of the same budget. No power saving in rank is used for this step.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}


open Filter
open scoped Topology

variable {S : Sequence.{u}} {P : S.RankProfile} {p t x : ℝ}

structure Cheap (S : Sequence.{u}) (p : ℝ) : Prop where
  lower : 1 < p
  upper : p < 2
  mix : ∀ᶠ i in atTop,
    HasMixer (S.A i) (powerBudget (S.n i) p) ((S.n i:ℝ)^(-12:ℝ))

theorem mixer_return {H : ℕ} {a : List ι} (h : HasMixer A H ρ)
    (ha : a.length ≤ H) :
    ∃ G : Draw ι, Route A (A.fullImage a) G (2*H)
      (A.rank a - A.minRank (3*H)) ρ := by
  obtain ⟨Ω,inst,e,W,hl,hm⟩ := h
  refine ⟨⟨Ω,inst,e,fun i => W i ++ a⟩,A.fullImage_nonempty _,
    fun i => (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset (W i) a),
    ?_,?_,hm.suffix a⟩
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

theorem select_draws {R : (i : ℕ) → Draw (S.Letter i) → Prop}
    (h : ∀ᶠ i in atTop, ∃ w, R i w) :
    ∃ w : (i : ℕ) → Draw (S.Letter i), ∀ᶠ i in atTop, R i (w i) := by
  classical
  refine ⟨fun i => if h : ∃ w, R i w then h.choose else Draw.pure [],?_⟩
  filter_upwards [h] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

theorem Cheap.mono (h : Cheap S p) (ht : p ≤ t) (hu : t < 2) : Cheap S t := by
  refine ⟨h.lower.trans_le ht,hu,?_⟩
  filter_upwards [h.mix] with i hi
  obtain ⟨Ω,inst,e,W,hl,hm⟩ := hi
  exact ⟨Ω,inst,e,W,fun j => (hl j).trans (powerBudget_mono (S.real_size_one i) ht),hm⟩

theorem triple_budget (h : P.Regular t x) :
    Tendsto (fun i => S.density i (3*powerBudget (S.n i) t)) atTop (𝓝 x) := by
  choose a ha he using fun i => (S.A i).exists_minRank (3*powerBudget (S.n i) t)
  have hs : S.WithinPower t a := by
    refine ⟨3,by norm_num,fun i => ?_⟩
    have hi := (Nat.cast_le.mpr (ha i) : ((a i).length:ℝ) ≤ _)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (powerBudget_le t) (by norm_num))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [h.eventual_lower hs b hb] with i hi
    unfold Sequence.wordDensity at hi
    rw [he i] at hi
    exact hi
  intro b hb
  filter_upwards [h.tendsto_budget.eventually (gt_mem_nhds hb)] with i hi
  exact lt_of_le_of_lt (S.density_antitone i (by omega)) hi

theorem pre_loss {a : (i : ℕ) → List (S.Letter i)} (ha : S.MinimizesAt t a)
    (h : P.Regular t x) :
    Tendsto (fun i => (((S.A i).rank (a i) -
      (S.A i).minRank (3*powerBudget (S.n i) t) : ℕ):ℝ) / S.n i) atTop (𝓝 0) := by
  have hz := (h.tendsto_min ha).sub (triple_budget h)
  rw [sub_self] at hz
  apply hz.congr'
  filter_upwards with i
  have hh := (S.A i).minRank_le ((ha i).1.trans (by omega :
    powerBudget (S.n i) t ≤ 3*powerBudget (S.n i) t))
  dsimp [Sequence.wordDensity,Sequence.density,DFA.rankR]
  rw [Nat.cast_sub hh, sub_div]

theorem error_limit (S : Sequence.{u}) :
    Tendsto (fun i => (S.n i:ℝ)^(-12:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun i => 1/(S.n i:ℝ)^(12:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<12)).comp S.size_tendsto)
  apply h.congr
  intro i
  rw [Real.rpow_neg (S.real_size_pos i).le, one_div]

theorem Cheap.ratio (c : Cheap S p) (D : S.ProfileDrop)
    (h : D.profile.Regular t x) (ht : p ≤ t) (ht' : t < 2) :
    ∃ k : ℕ, 1 ≤ k ∧ x = k * D.x := by
  have hc := c.mono ht ht'
  have hx := (D.profile.terminal_pos D.record).trans_le
    (h.terminal_le (by linarith only [ht']))
  obtain ⟨Q,hQ,hQ'⟩ := exists_between D.left_lt
  obtain ⟨w,hw⟩ := S.exists_interior_price Q
  obtain ⟨hd,hl⟩ := D.first.interior_chart D.record le_rfl
    ((D.ordered.trans D.right_lt).le) hQ hQ' hw
  obtain ⟨a,ha⟩ := S.exists_minimizesAt t
  obtain ⟨G,hG⟩ := select_draws (hc.mix.mono fun i hi => mixer_return hi (ha i).1)
  refine First.integer_raw (G := G) (B := fun i => 2*powerBudget (S.n i) t) hx (D.pos.trans D.drop) hQ (h.tendsto_min ha) ?_
    (pre_loss ha h) (error_limit S) hw hd (hl _ hQ)
  have hh := (tendsto_rpow_atTop (sub_pos.mpr ht')).comp S.size_tendsto
  filter_upwards [hG,hh.eventually (eventually_ge_atTop 2)] with i hi hz
  refine ⟨hi,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  change (2:ℝ) ≤ (S.n i:ℝ)^(2-t) at hz
  refine (mul_le_mul hz (powerBudget_le t) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (S.real_size_pos i), sub_add_cancel]

end Cerny.Rowan
