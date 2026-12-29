module

public import Cerny.KernelDescend
public import Cerny.KernelPhysical
public import Cerny.KernelTransfer

/-!
# Common selector. Evaluation classes on the first open chart

The absence of a jump at two is used only to transfer the initial
support lower bound. The estimates therefore also apply to other
selectors whose support is already large on the first open chart.
-/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

open Filter Real

variable {S : Sequence.{u}} {P : CaseASequence S} {W : (i : ℕ) → List (S.Letter i)}

theorem separated_of_support
    (hh : ∀ᶠ i in atTop, P.D.x/4*S.n i ≤
      ((active (S.A i) (chart P i) (W i)).card:ℝ))
    {β : ℝ} (hβ : 0 < β) : Rare P W β := by
  let δ := min (1/2) ((P.D.p-2)/6)
  have hd : 0 < δ := lt_min (by norm_num) (by linarith only [P.D.left_lt])
  have he : δ ≤ 1/2 := min_le_left _ _
  have hp : 2 + 6*δ ≤ P.D.p := by
    linarith only [show δ ≤ (P.D.p-2)/6 from min_le_right _ _]
  have hx := P.D.pos.trans P.D.drop
  refine Abundant.all (g := 1-δ/4) ?_ (by linarith only [hd]) hβ
  refine ⟨P.D.x/8,by positivity,?_⟩
  filter_upwards [hh,P.routed.full_input (half_lt_self hx) hd,
    Pulse.eventually_power S hd (96/P.D.x),
    Pulse.eventually_power S (show 0 < 2*δ by positivity) 5,
    Pulse.eventually_power S (show 0 < δ/2 by positivity) 12,
    Pulse.eventually_power S (show 0 < δ/4 by positivity) 2,
    Pulse.eventually_power S (show (0:ℝ) < 12 by norm_num) 8] with i hsup hi ha ht hs hM hρ
  obtain ⟨Ω,inst,p,V,hv⟩ := hi
  let _ : Fintype Ω := inst
  have hf := hv (2+2*δ) le_rfl (by linarith only [hd,hp])
  have hf' := hv (2+4*δ) (by linarith only [hd]) (by linarith only [hp])
  have hn := S.real_size_one i
  have hn' := S.real_size_pos i
  have hl : P.D.x/8*S.n i ≤ ((chart P i).card:ℝ)/4 := by
    have hh : P.D.x/2*S.n i ≤ (chart P i).card := hf.dense
    linarith only [hh]
  refine hl.trans (physical_small (D := W i) hf hf' hn hd
    (by linarith only [he]) ?_ ?_ ?_ ?_)
  · have hh := Scale.Point.budget_mul hn'
      (show ((5:ℕ):ℝ) ≤ (S.n i:ℝ)^(2*δ) by simpa using ht) (2+2*δ)
    rw [show 2+2*δ+2*δ=2+4*δ by ring] at hh
    exact hh.trans (by omega)
  · rw [rpow_neg hn'.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hρ
  · have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).mp ha)
      (show 0 ≤ (S.n i:ℝ)^(1-δ) by positivity)
    rw [mul_comm _ P.D.x, mul_assoc, ← rpow_add hn',
      show δ+(1-δ) = 1 by ring, rpow_one] at h
    linarith only [hsup, h, mul_pos hx hn']
  · refine le_trans (b := (S.n i:ℝ)^(1-δ/2)) (Marker.rpow_factor hn' ?_)
      (Marker.cell_bound hn (by linarith only [he]) ?_)
    · rwa [show 1-δ/2-(1-δ)=δ/2 by ring]
    · rwa [show 1-δ/4-(1-δ/2)=δ/4 by ring]

theorem separated (P : CaseASequence S) (r : P.PreTwo) (hj : r.j = 1)
    {β : ℝ} (hβ : 0 < β) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ((wide (S.A i) ((S.A i).fullImage (P.q i).B) (r.selector.D i)
        (powerBudget (S.n i) β)).card:ℝ) ≤ ε*(S.n i:ℝ) :=
  separated_of_support (P := P) (W := r.selector.D) (carried P r hj) hβ

end Cerny.Kernel
