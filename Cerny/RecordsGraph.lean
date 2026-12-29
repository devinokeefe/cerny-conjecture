module

public import Cerny.RecordsCalibrationLimit
public import Cerny.CorrectionInitial

/-!
# S2. Retaining almost all labels at a fixed graph threshold

The cohit threshold is independent of the fraction discarded.
The degree constant may depend on that fraction.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Stat

universe u

variable {S : Sequence.{u}} {α δ x P y : ℝ} {F : Family S α δ x}
    {L : (i : ℕ) → List (List (S.Letter i))}

theorem Family.positive_cutoff (F : Family S α δ x) (i : ℕ) : 0 < (F.chart i).d :=
  Nat.cast_pos.mp ((Real.rpow_pos_of_pos (S.real_size_pos i) _).trans_le (F.chart i).f.lower)

theorem Family.early_le (F : Family S α δ x) (i : ℕ) : (F.chart i).d₀ ≤ (F.chart i).d := by
  have h1 : (S.n i : ℝ)^(-δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (S.real_size_one i) (neg_nonpos.mpr F.room.le)
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [(F.chart i).f.relative, Nat.cast_nonneg (α := ℝ) (F.chart i).d₀,
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (F.chart i).d)]

namespace Certificate

variable (c : Certificate F P y L)
include c

theorem accumulated :
    Tendsto (fun i => ((L i).length : ℝ) *
      (((S.A i).rank (F.chart i).B : ℝ) * (S.n i : ℝ)^(-12:ℝ))) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) _ c.cost
  intro i
  have hn := S.real_size_pos i
  have hc : ((L i).length : ℝ) ≤ charge (F.chart i).b (L i) :=
    Nat.cast_le.mpr (count_le_charge (F.chart i).f.access_positive _)
  have hm : ((S.A i).rank (F.chart i).B : ℝ) ≤ S.n i := by
    exact_mod_cast ((S.A i).rank_le_card _).trans_eq (Fintype.card_fin _)
  have hu : (S.n i : ℝ)^(-12:ℝ) ≤ (S.n i : ℝ)^(-4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (S.real_size_one i) (by norm_num)
  apply (mul_le_mul hc (mul_le_mul hm hu (by positivity) hn.le)
    (by positivity) (by positivity)).trans_eq
  rw [Real.rpow_neg hn.le, show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

theorem initial_graph {j : ℕ} (hj : 1 ≤ j) (hx : x = (j : ℝ) * y) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop,
      let w := F.chart i
      let A := S.A i
      let X := run w.f.program.G (L i)
      let T := fun s => A.act (A.fullImage w.B) (X.word s)
      ∃ U ⊆ A.fullImage w.B, ((A.fullImage w.B \ U).card : ℝ) ≤ ε * S.n i ∧
        ∀ x ∈ U, ((Sparse.graph U X.law T a x).card : ℝ) ≤ D * w.d := by
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  refine ⟨1 / (2 * (j : ℝ)^2), by positivity, ?_⟩
  intro ε hε
  let R := 128 * (j + 1 : ℝ)^2
  have hR : 0 < R := by unfold R; positivity
  let θ := min 1 (ε / R / 2)
  have hθ : 0 < θ := lt_min zero_lt_one (by positivity)
  have hsmall : R * θ < ε := by
    rw [mul_comm, ← lt_div_iff₀ hR]
    exact (min_le_right _ _).trans_lt (half_lt_self (by positivity))
  have hlim := ((((tendsto_const_nhds (x := θ)).add (c.error hj'.le hx)).add
    c.accumulated).add F.early).const_mul R
  simp only [add_zero] at hlim
  refine ⟨64 / θ^3, by positivity, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds hsmall)] with i hi
  obtain ⟨U, hu, hsize, hdegree⟩ := Sparse.initial_graph (F.chart i).f
    (c.optimal i).allows hj hθ (min_le_left _ _) (F.positive_cutoff i) (F.early_le i)
  refine ⟨U, hu, hsize.trans ?_, fun x hxu => (hdegree x hxu).trans_eq (by ring)⟩
  have hn := S.real_size_pos i
  apply le_trans _ (mul_le_mul_of_nonneg_right hi.le hn.le)
  unfold R Window.error
  field_simp
  exact le_of_eq (by ring)

end Certificate

end Cerny.Stat
