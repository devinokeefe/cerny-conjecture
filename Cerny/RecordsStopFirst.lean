module

public import Cerny.RecordsStopSavings

/-!
# The pre-two chart. From a subquadratic physical mixer to Rowan's setting

The old first chart has limiting density D.x above two.
The new density x just below two is j times D.x.
The last open density D.z is independent of both choices.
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

theorem Cheap.first (c : Cheap S p) (D : S.ProfileDrop) :
    ∃ (q x : ℝ) (j : ℕ) (ξ : ℝ), p < q ∧ q < 2 ∧ 0 < x ∧ 1 ≤ j ∧
      x = j*D.x ∧ D.profile.ConstantOn q 2 x ∧ 0 < ξ ∧ ξ ≤ 1/4 ∧
      ∃ f : First S x ξ,
        ∀ᶠ i in atTop, (f.a i).length ≤ powerBudget (S.n i) (2-20*ξ) := by
  obtain ⟨q,y,j,hq,hq',hy,hj,he,hinterval⟩ := c.plateau D
  let ξ := (2-q)/40
  have ht : 0 < ξ := by unfold ξ; linarith only [hq']
  have hv : ξ ≤ 1/4 := by unfold ξ; linarith only [hq,c.lower]
  have hq0 : q = 2-40*ξ := by unfold ξ; ring
  have hreg (r : ℝ) (hl : 0 < r) (hu : r < 40) :
      D.profile.Regular (2-r*ξ) y :=
    hinterval.regular (by rw [hq0]; nlinarith only [ht,hu]) (by nlinarith only [ht,hl])
  obtain ⟨a,ha⟩ := S.exists_interior_price (2-4*ξ)
  have hbase := hreg 30 (by norm_num) (by norm_num)
  have hend := hreg 2 (by norm_num) (by norm_num)
  obtain ⟨hden,hshort⟩ := c.interior D.record (by linarith only [hq,hq0,ht])
    (by linarith only [ht]) (by linarith only [ht]) (by linarith only [ht])
    hbase hend ha
  let H := fun i => powerBudget (S.n i) (2-20*ξ)
  have hw : ∀ᶠ i in atTop, (a i).length ≤ H i := by
    have hs := Sequence.negligible_length_of_log_bound
      (show 2-30*ξ < 2-20*ξ by linarith only [ht]) hshort
    filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have hn := S.real_size_pos i
    apply Nat.le_floor
    simpa only [one_mul] using (div_lt_iff₀ (by positivity :
      0 < (S.n i:ℝ)^(2-20*ξ))).mp hi |>.le
  have hh := twice_fits S (show 2-20*ξ < 2-10*ξ by linarith only [ht])
  have hm := (c.mono (by linarith only [ht,hq,hq0] : p ≤ 2-20*ξ)
    (by linarith only [ht])).mix
  obtain ⟨G,hG⟩ := select_draws ((hm.and (hw.and hh)).mono fun i hi =>
    cheap_draw (S.real_size_one i) hi.1 hi.2.1 hi.2.2 (ha i))
  refine ⟨q,y,j,ξ,hq,hq',hy,hj,he,hinterval,ht,hv,
    ⟨a,G,fun i => 2*H i,fun i => powerBudget (S.n i) (1-6*ξ),
      fun i => (S.n i:ℝ)^(-12:ℝ), hden, ?_, ?_⟩, hw⟩
  · filter_upwards [hG,hh,cheap_deficit hy ht hden] with i hi hu hd
    exact ⟨hi,hu,hd,small_error (S.real_size_one i)⟩
  have hfin : D.profile.Regular (2-ξ) y := by
    simpa using hreg 1 (by norm_num) (by norm_num)
  apply cheap_returns hfin hden
  exact hw.mono fun i hi => hi.trans
    (powerBudget_mono (S.real_size_one i) (by linarith only [ht]))

end Cerny.Rowan
