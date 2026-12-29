module

public import Cerny.RecordsDiscrepancy
public import Cerny.PhaseStatSmall

/-!
# S2. Calibration and the integer divisor along a certificate

The calibrated row differs from the ordinary count row by negligible
normalized mass. Any positive gap from the integers would contribute
at least this gap times the expected image size to the discrepancy.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Stat

open Cerny.Scale Cerny.Chart

universe u

def Window.error {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {α δ : ℝ}
    (w : Window A α δ) (L : List (List ι)) (j : ℝ) : ℝ :=
  discrepancy A w.B (referenceRow A w.B w.p w.W) j (run w.f.program.G L)

namespace Certificate

variable {S : Sequence.{u}} {α δ x P y : ℝ} {F : Family S α δ x}
    {L : (i : ℕ) → List (List (S.Letter i))} (c : Certificate F P y L)

include c

theorem ratio :
    Tendsto (fun i => (F.chart i).f.program.rank (L i) / (S.A i).rank (F.chart i).B)
      atTop (𝓝 (y / x)) := by
  apply (c.density.div F.density F.positive.ne').congr'
  exact Eventually.of_forall fun i => div_div_div_cancel_right₀ (S.real_size_pos i).ne' _ _

theorem error {j : ℝ} (hj : 0 ≤ j) (hx : x = j * y) :
    Tendsto (fun i => (F.chart i).error (L i) j / S.n i) atTop (𝓝 0) := by
  have ha := (F.density.sub (c.density.const_mul j)).abs
  rw [← hx, sub_self, abs_zero] at ha
  have hb : Tendsto (fun i => 1 / (S.n i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop S.size_tendsto
  have ht := ha.add ((hb.add (c.replay.const_mul 2)).const_mul j)
  simp only [mul_zero, add_zero] at ht
  apply squeeze_zero (fun i => div_nonneg (discrepancy_nonneg ..) (S.real_size_pos i).le) _ ht
  intro i
  apply (div_le_div_of_nonneg_right ((F.chart i).f.calibration (c.optimal i) j hj)
    (S.real_size_pos i).le).trans_eq
  rw [← mul_div_assoc j, ← sub_div, abs_div, abs_of_pos (S.real_size_pos i)]
  ring

theorem count_error {j : ℝ} (hj : 0 ≤ j) (hx : x = j * y) :
    Tendsto (fun i => discrepancy (S.A i) (F.chart i).B
      (setRow ((S.A i).fullImage (F.chart i).B)) j (run (F.chart i).f.program.G (L i)) /
      S.n i) atTop (𝓝 0) := by
  have ht := (c.error hj hx).add (F.early.const_mul 2)
  simp only [mul_zero, add_zero] at ht
  apply squeeze_zero (fun i => div_nonneg (discrepancy_nonneg ..) (S.real_size_pos i).le) _ ht
  intro i
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (S.real_size_pos i).le
  exact (discrepancy_compare _ _ _ _ _ _).trans
    (add_le_add le_rfl (F.chart i).f.reference_close)

theorem integer : ∃ j : ℕ, 1 ≤ j ∧ x = j * y := by
  let t := x / y
  have ht : 0 < t := div_pos F.positive c.positive
  have he : x = t * y := (div_mul_cancel₀ x c.positive.ne').symm
  let J := ⌊t⌋₊
  suffices h : (J : ℝ) = t by
    refine ⟨J, Nat.cast_pos.mp (h.symm ▸ ht : (0:ℝ) < J), ?_⟩
    rwa [h]
  have hJ : (J : ℝ) ≤ t := Nat.floor_le ht.le
  by_contra hn
  let g := min (t - J) ((J : ℝ) + 1 - t)
  have hg : 0 < g := lt_min (sub_pos.mpr (lt_of_le_of_ne hJ hn))
    (sub_pos.mpr (Nat.lt_floor_add_one _))
  have hgap (k : ℕ) : g ≤ |(k : ℝ) - t| := by
    by_cases hk : k ≤ J
    · apply (min_le_left _ _).trans
      apply le_trans _ (neg_le_abs _)
      linarith only [(Nat.cast_le.mpr hk : (k : ℝ) ≤ J)]
    · apply (min_le_right _ _).trans
      apply le_trans _ (le_abs_self _)
      have hu : (J : ℝ) + 1 ≤ k := by exact_mod_cast (show J + 1 ≤ k by omega)
      linarith only [hu]
  have hbad : g * y ≤ 0 := by
    apply le_of_tendsto_of_tendsto' (c.density.const_mul g) (c.count_error ht.le he)
    intro i
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (discrepancy_gap _ _ _ hgap) (S.real_size_pos i).le
  exact not_lt_of_ge hbad (mul_pos hg c.positive)

end Certificate

end Cerny.Stat
