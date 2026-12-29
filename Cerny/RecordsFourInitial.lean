module

public import Cerny.RecordsFourMargin

/-!
# Choosing the pre-two chart with a pointwise coverage certificate

First trim once by simultaneous cuts. The pre-two integer and both
limiting densities are unchanged. The large-support theorem is applied
anew to the trimmed first chart.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

open Chart

variable {H M : ℕ} {T Y R : Finset (Fin n)} {w u D : List ι}
    {U : Draw ι} {p : Fin n → ℝ} {b p₀ e : ℝ}

open Filter
open scoped Topology

variable {S : Sequence.{u}} {ξ η : ℝ}

def Initial (P : CaseASequence S) (r : P.PreTwo) : Prop :=
  ∃ X : (i : ℕ) → Finset (Fin (S.n i)),
    Tendsto (fun i => ((X i).card:ℝ) / S.n i) atTop (𝓝 r.x) ∧
    ∀ᶠ i in atTop, (X i).Nonempty ∧ ∃ w V,
      Refresh (S.A i) (X i) V w (r.first.B i) (r.first.ρ i) ∧
      (S.A i).act (X i) w = (S.A i).fullImage (r.first.a i)

def Routed (P : CaseASequence S) (r : P.PreTwo) : Prop :=
  ∀ᶠ i in atTop, ∀ j, ∃ v, (r.first.G i).word j = v ++ r.first.a i

theorem initial_rank (P : CaseASequence S) (r : P.PreTwo) :
    ∃ r' : P.PreTwo, r'.j = r.j ∧ Initial P r' ∧ r'.q = r.q ∧
      (∀ i, (S.A i).rank (r'.first.a i) ≤ (S.A i).rank (r.first.a i)) ∧
      (Routed P r → Routed P r') := by
  let X (i : ℕ) := (S.A i).fullImage (r.first.a i)
  let f := r.first
  let ξ := r.ξ
  have hr : 0 < ξ := r.margin
  let η := min (ξ/4) ((2-r.q)/2)
  have hη : 0 < η := lt_min (by positivity) (by linarith only [r.upper])
  have hη₁ : η ≤ ξ/4 := min_le_left _ _
  have hη₂ : η ≤ (2-r.q)/2 := min_le_right _ _
  have hη' : η ≤ 1/4 := by linarith only [hη₁,show ξ ≤ 1/4 from r.small]
  obtain ⟨t,w,hw⟩ := select_refresh (X:=X) (G:=f.G) (B:=f.B) (d:=f.d) (ρ:=f.ρ)
    hr r.small (f.ready.mono fun i hi => ⟨hi.1,hi.2.2⟩)
  let a := fun i => f.a i ++ w i
  let B := fun i => f.B i + t*f.B i
  let d := fun i => f.d i + t*f.d i
  let G := fun i => close (f.G i) (w i)
  have hc : ∀ᶠ i in atTop, (a i).length ≤ powerBudget (S.n i) (2-20*η) ∧
      (B i:ℝ) ≤ (S.n i:ℝ)^(2-20*η) := by
    filter_upwards [hw, r.short, f.ready, Pulse.eventually_power S
      (show 0 < (2-20*η)-(2-10*ξ) by linarith only [hη₁,hr]) (t+1)] with i hi ha hg ht
    obtain ⟨hl,hb⟩ := costs (S.real_size_one i) hr.le hg.2.1 ha ht
    refine ⟨?_,hb⟩
    unfold a
    rw [List.length_append]
    exact (Nat.add_le_add_left hi.1.1 _).trans hl
  have hl : ∀ᶠ i in atTop, (a i).length ≤ powerBudget (S.n i) (2-η) :=
    hc.mono fun i hi => hi.1.trans
      (powerBudget_mono (S.real_size_one i) (by linarith only [hη]))
  have hreg : P.D.profile.Regular (2-η) r.x :=
    r.interval.regular (by linarith only [hη₂,r.upper]) (by linarith only [hη])
  have hd : Tendsto (fun i => S.wordDensity i (a i)) atTop (𝓝 r.x) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hreg.tendsto_budget f.density
    · filter_upwards [hl] with i hi
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((S.A i).minRank_le hi)) (Nat.cast_nonneg _)
    · filter_upwards with i
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      unfold a
      rw [DFA.rank,DFA.fullImage_append]
      exact (S.A i).card_act_le _ _
  have hready : ∀ᶠ i in atTop,
      Route (S.A i) ((S.A i).fullImage (a i)) (G i) (B i) (d i) (f.ρ i) ∧
      (B i : ℝ) ≤ (S.n i : ℝ)^(2-10*η) ∧
      d i * (S.n i : ℝ)^η ≤ (S.A i).rank (a i) ∧
      f.ρ i * (S.n i : ℝ)^4 ≤ 1 := by
    filter_upwards [hc, hw, f.ready, Pulse.eventually_power S
      (show 0 < ξ-η by linarith only [hη₁,hr]) (2*(t+1))] with i hi hu hg hs
    have h₁ := hu.1.route hg.1
    have h₂ := hu.1.saving (S.real_size_one i) hη.le hg.2.2.1 hs
    have h₃ := hi.2.trans (Real.rpow_le_rpow_of_exponent_le (S.real_size_one i)
      (show 2-20*η ≤ 2-10*η by linarith only [hη]))
    unfold a
    rw [DFA.rank,DFA.fullImage_append]
    exact ⟨h₁,h₃,h₂,hg.2.2.2⟩
  let f' : First S r.x η :=
    ⟨a,G,B,d,f.ρ,hd,hready,cheap_returns hreg hd hl⟩
  let r' : P.PreTwo :=
    ⟨⟨⟨r.x,η,r.positive,hη,hη',f'⟩,r.j,r.one,r.above,r.last,r.selector,
      f'.large_support P.D r.positive hη hη'⟩,r.t,r.q,r.cheap,r.below,r.upper,
        r.interval,hc.mono fun _ hi => hi.1⟩
  have hrank (i : ℕ) : (S.A i).rank (a i) ≤ (S.A i).rank (r.first.a i) := by
    unfold a
    rw [DFA.rank,DFA.fullImage_append]
    exact (S.A i).card_act_le _ _
  have hrouted : Routed P r → Routed P r' := by
    intro hend
    filter_upwards [hend] with i hi
    intro j
    obtain ⟨v,hv⟩ := hi j
    refine ⟨v,?_⟩
    change (r.first.G i).word j ++ w i = v ++ (r.first.a i ++ w i)
    rw [hv,List.append_assoc]
  refine ⟨r',rfl,⟨X,f.density,?_⟩,rfl,hrank,hrouted⟩
  filter_upwards [hw] with i hi
  obtain ⟨U,hU⟩ := hi.2
  refine ⟨(S.A i).fullImage_nonempty _,w i,U,hU,?_⟩
  exact ((S.A i).fullImage_append (f.a i) (w i)).symm

theorem initial (P : CaseASequence S) (r : P.PreTwo) :
    ∃ r' : P.PreTwo, r'.j = r.j ∧ Initial P r' := by
  obtain ⟨r',hj,h,_,_⟩ := initial_rank P r
  exact ⟨r',hj,h⟩

end Cerny.Four

