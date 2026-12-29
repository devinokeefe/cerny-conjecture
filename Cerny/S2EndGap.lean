module

public import Cerny.S2Gap
public import Cerny.S2Through

/-!
# S2. The physical terminal test with a calibrated statistical list
-/

@[expose] public section

namespace Cerny.Stat.Window

open Cerny.Chart Cerny.Scale

variable {n : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {α δ : ℝ} (w : Window A α δ)

/-- S2.38. The discrepancy in this estimate is the one from statistical
calibration, taken before the last physical word. -/
theorem end_gap {s : List ι} {p j t g : ℝ} (hs : A.PriceMinimizer p s)
    (hp : 0 ≤ p) (S : List (List ι)) (hj : 0 ≤ j)
    (hg : ∀ k : ℕ, g ≤ |(k : ℝ) - t|) :
    let q := (A.rank s : ℝ) / A.rank w.B
    (q * j * g - |q * j * t - 1|) * A.rank s ≤
      q * w.error S j + (1 + 2 * (p * (↑(w.b + charge w.b S + s.length) : ℝ))) := by
  intro q
  let μ := referenceRow A w.B w.p w.W
  let X := run w.f.program.G S
  have hq : 0 ≤ q := by unfold q; positivity
  let T := fun i => A.act (A.fullImage w.B) (X.word i)
  have he : w.error S j = X.law.mean (fun i =>
      massAbs (A.pushRow (X.word i) μ - j • setRow (T i))) := by
    unfold error
    rw [discrepancy_eq]
    have hflag (x : Fin n) (U : Finset (Fin n)) : flag (x ∈ U) = setRow U x := by
      by_cases hx : x ∈ U <;> simp [setRow, hx]
    simp only [X, T, μ, hflag, massAbs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ := X.law.exists_le_mean (fun i =>
    massAbs (A.pushRow (X.word i) μ - j • setRow (T i)))
  have h := gap_total A s (T i) (A.pushRow (X.word i) μ) hq hj hg
  rw [← DFA.pushRow_append] at h
  apply h.trans
  apply add_le_add (mul_le_mul_of_nonneg_left (hi.trans_eq he.symm) hq)
  apply (w.terminal_read hs hp (X.word i)).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hp)
    (by norm_num))
  exact Nat.cast_le.mpr (Nat.add_le_add (Nat.add_le_add le_rfl
    (w.f.program.run_length S i)) le_rfl)

end Cerny.Stat.Window
