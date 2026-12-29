module

public import Cerny.RecordsStopExcess

/-!
# Stopped product. Drift of the stationary terminal reference row
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {a : ℝ}

theorem drift (hY : Y.Nonempty) (hm : Mixer A G.law G.word ρ) (ha : 0 < a)
    (v : List ι) :
    let p := a • row A Y G
    massAbs ((fun x => G.law.mean fun i => A.pushRow (v ++ G.word i) p x) - p) ≤
      a * Y.card * ρ := by
  intro p
  let m := a * Y.card
  have hp : 0 < m := mul_pos ha (Nat.cast_pos.mpr (Finset.card_pos.mpr hY))
  have hn (x : Fin n) : 0 ≤ p x := mul_nonneg ha.le (row_nonneg ..)
  have ht : ∑ y, A.pushRow v p y = m := by
    simp only [DFA.pushRow_sum, p, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, row_mass, m]
  let ν : FiniteLaw (Fin n) := {
    wt := fun y => A.pushRow v p y / m
    nonneg := fun y => div_nonneg (push_nonneg A hn _ y) hp.le
    sum_eq_one := by rw [← Finset.sum_div, ht, div_self hp.ne']
  }
  let π := FiniteLaw.uniformOn Y hY
  have he (x : Fin n) :
      m * (A.wordLaw G.law G.word ν).wt x =
        G.law.mean fun i => A.pushRow (v ++ G.word i) p x := by
    rw [DFA.wt_wordLaw, ← G.law.mul_mean]
    apply congrArg G.law.mean
    funext i
    rw [FiniteLaw.mean, Finset.mul_sum, DFA.pushRow_append, DFA.pushRow_apply]
    apply Finset.sum_congr rfl
    intro y _
    change m * (A.pushRow v p y / m * flag _) = _
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
    by_cases h : A.evalFrom y (G.word i) = x <;> simp [h, flag]
  have he' (x : Fin n) : m * (A.wordLaw G.law G.word π).wt x = p x := by
    rw [show m = a * Y.card by rfl, mul_assoc]
    exact congrArg (a * ·) (meanCounts_eq A hY G.law G.word x).symm
  have h := mul_le_mul_of_nonneg_left (hm.inputs ν π) hp.le
  rw [FiniteLaw.lone, Finset.mul_sum] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro x _
  rw [Pi.sub_apply, ← he, ← he', ← mul_sub, abs_mul, abs_of_pos hp]

theorem drift_suffix (hY : Y.Nonempty) (hm : Mixer A G.law G.word ρ) (ha : 0 < a)
    (v u : List ι) :
    let p := a • row A Y G
    ∑ x, |(G.law.mean fun i => A.pushRow (v ++ G.word i ++ u) p x) -
      A.pushRow u p x| ≤ a * Y.card * ρ := by
  intro p
  have hh := (Scale.push_lone A u _ _).trans (drift hY hm ha v)
  simpa only [massAbs, Pi.sub_apply, Scale.push_mean, ← DFA.pushRow_append] using hh

end Cerny.Rowan
