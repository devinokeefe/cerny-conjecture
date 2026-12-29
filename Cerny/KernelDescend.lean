module

public import Cerny.KernelScales
public import Cerny.KernelExtract

/-! # Evaluations. Descent of a bound on the large classes -/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

open Real Filter

variable {S : Sequence.{u}} {P : CaseASequence S} {W : (i : ℕ) → List (S.Letter i)}
    {α g s : ℝ}

/-- A positive fraction of coordinates lie in classes of size at most n^g. -/
def Abundant (P : CaseASequence S) (W : (i : ℕ) → List (S.Letter i)) (g : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c*(S.n i) ≤
    (Marker.small (chart P i) (eval (S.A i) (chart P i) (W i)) (powerBudget (S.n i) g)).card

/-- Every prescribed positive fraction eventually dominates all
coordinates lying in classes of size above n^s. -/
def Rare (P : CaseASequence S) (W : (i : ℕ) → List (S.Letter i)) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ((wide (S.A i) (chart P i) (W i) (powerBudget (S.n i) s)).card:ℝ) ≤ ε*S.n i

theorem Rare.abundant (h : Rare P W s) : Abundant P W s := by
  have hx := P.D.pos.trans P.D.drop
  have hh : 0 < P.D.x/4 := by positivity
  refine ⟨_,hh,?_⟩
  filter_upwards [h _ hh,
    P.routed.toCommon.chart_density.eventually (lt_mem_nhds (half_lt_self hx))] with i he hi
  have hlow : P.D.x/2*S.n i < (chart P i).card := (lt_div_iff₀ (S.real_size_pos i)).mp hi
  have hsub : Marker.small (chart P i) (eval (S.A i) (chart P i) (W i))
      (powerBudget (S.n i) s) ⊆ chart P i := filter_subset _ _
  rw [wide_eq, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)] at he
  linarith only [hlow, he]

theorem Abundant.descend (h : Abundant P W g) (ha : 0 < α) (hp : 2+9*α ≤ P.D.p)
    (hs : 0 < s) (hg : g < 1) (hsg : g < s+α) : Rare P W s := by
  obtain ⟨c,hc,hsmall⟩ := h
  obtain ⟨_,β,_,hβ,hrec⟩ := P.D.record
  obtain ⟨u,hu,hu'⟩ := exists_between (show max 0 (g-α) < s from max_lt hs (by linarith))
  obtain ⟨hu,hu₀⟩ := max_lt_iff.mp hu
  intro ε hε
  have hδ : 0 < ε/8 := by positivity
  obtain ⟨τ,hτ,hgrowth⟩ := Marker.growth.{u,0} hu ha hg
    (show g < u+α by linarith only [hu₀]) hδ hβ (show 0 < 4*α by positivity)
  filter_upwards [first_stage P ha hp,hrec,hsmall,S.grows.eventually hgrowth,
    Marker.log_eventual S ha, Pulse.eventually_power S ha (64/ε),
    Pulse.eventually_power S (sub_pos.mpr hu') 2, Pulse.eventually_power S hτ (2/c)]
      with i hstage hcng hsmall' hgrow hl hbig hK hcut
  obtain ⟨d,hd,hstab,hloss⟩ := hstage
  have hn := S.real_size_one i
  have hpos := S.real_size_pos i
  by_contra! hw
  have he := reward hn ha hε hbig hl hd hw
  obtain ⟨L,R,U,hR,hi,hm,hU,hf,hwid⟩ := extraction hn hδ.le
    (by positivity : 0 ≤ (S.n i:ℝ)^(-α)) hstab hloss he
  have hu' := Marker.cell_bound hn hu hK
  have h₁ := hgrow (S.A i) (chart P i) L R (P.q i).B
    (eval (S.A i) (chart P i) (W i)) U hcng.2.2.1 rfl
    (fun j => (Nat.cast_le.mpr (hR j)).trans hd) hi hm
    ((div_le_div_of_nonneg_right hu' (by norm_num : (0:ℝ) ≤ 8)).trans hU) hf hwid
  have h₂ : 2*(S.n i:ℝ) ≤ c*(S.n i:ℝ)^τ*(S.n i:ℝ) := by
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hcut) hpos.le
  have h₃ := mul_le_mul_of_nonneg_right (hsmall'.trans h₁)
    (show 0 ≤ (S.n i:ℝ)^τ by positivity)
  rw [← rpow_add hpos, sub_add_cancel, rpow_one] at h₃
  linarith only [h₂,h₃,hpos]

theorem Abundant.all (h : Abundant P W g) (hg : g < 1) (hs : 0 < s) : Rare P W s := by
  have hp := P.D.left_lt
  let t := (P.D.p - 2) / 18
  have ht : 0 < t := by unfold t; linarith only [hp]
  have hα : 0 < 2*t := by positivity
  have hgap : 2 + 9*(2*t) ≤ P.D.p := by unfold t; linarith only [hp]
  obtain ⟨j,hj⟩ := exists_nat_gt ((g-s)/t)
  have hbound : g ≤ s+j*t := by linarith only [(div_lt_iff₀ ht).mp hj]
  clear hj
  induction j generalizing g with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hbound
    exact h.descend hα hgap hs hg (by linarith only [hbound,ht])
  | succ j ih =>
    by_cases hsmall : g < s+2*t
    · exact h.descend hα hgap hs hg hsmall
    have h' := h.descend hα hgap (show 0 < g-t by linarith only [hsmall,hs,ht]) hg
      (by linarith only [ht])
    rw [Nat.cast_succ] at hbound
    exact ih h'.abundant (by linarith only [hg,ht]) (by linarith only [hbound])

end Cerny.Kernel
