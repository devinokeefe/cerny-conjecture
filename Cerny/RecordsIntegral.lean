module

public import Cerny.RecordsRatio
public import Cerny.RecordsProfile
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Choose

/-!
# Part 1, R3. Integrality from comparison of two returned images

Only the two specified uniform rows need comparison. For each fixed J the
coefficient is 1−2⁻ᴶ at cost Jn². If the limiting ratio is strictly between
k and k+1, choose J large enough to preserve the first strict inequality.
The finite gap estimate then contradicts stability of the two returned
images. No common mixing law over all starting states is needed.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

universe u

namespace DFA.StronglyConnected

variable {α : Type u} {n : ℕ} {A : DFA α (Fin n)}

theorem block_comparison (hc : A.StronglyConnected) (J : ℕ) :
    A.WordComparison (J * n ^ 2) (1 - (1 / 2 : ℝ) ^ J) := by
  have hn : (1 : ℝ) ≤ n := by
    have h := A.card_pos
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : (1 : ℝ) / n ≤ 1 := (div_le_one hn0).mpr hn
  have he : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_div_cancel₀ _ hn0.ne'
  have hg := DFA.geometric_gain (by positivity) hx n he.le
  rw [he] at hg
  have hpow : (1 - 1 / (n : ℝ)) ^ n ≤ 1 / 2 := by linarith
  have hb := hc.wordComparison (J * n)
  rw [Fintype.card_fin, mul_assoc, ← sq, Nat.mul_comm J n, pow_mul] at hb
  exact hb.mono (sub_le_sub_left (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hx) _) hpow J) _)

end DFA.StronglyConnected

namespace Cerny.Sequence

variable (S : Sequence.{u})

/-- Density of the image of a specified word. -/
def wordDensity (i : ℕ) (w : List (S.Letter i)) : ℝ :=
  ((S.A i).rank w : ℝ) / S.n i

/-- The two starting rank limits persist after inserting any quadratic
comparison and returning first to a, then to b. -/
def StableReturns (a b : (i : ℕ) → List (S.Letter i)) (x z : ℝ) : Prop :=
  ∀ (J : ℕ) (v : (i : ℕ) → List (S.Letter i)),
    (∀ i, (v i).length ≤ J * S.n i ^ 2) →
    Tendsto (fun i => S.wordDensity i (a i ++ (v i ++ a i))) atTop (𝓝 x) ∧
    Tendsto (fun i => S.wordDensity i (b i ++ (v i ++ (a i ++ b i)))) atTop (𝓝 z)

def ratioGap (q : ℝ) (k : ℕ) (x z : ℝ) : ℝ :=
  (q * x - (k : ℝ) * z) * (((k : ℝ) + 1) * z - x)

def ratioCost (q : ℝ) (k : ℕ) (x z x' z' : ℝ) : ℝ :=
  ((k : ℝ) + 1) * (q * x * (z - z') + z * (x - x'))

theorem normalized_witness (i : ℕ) (a b : List (S.Letter i))
    (q : ℝ) (J k : ℕ) (hq : 0 ≤ q)
    (hcomp : (S.A i).WordComparison (J * S.n i ^ 2) q)
    (hk : (k : ℝ) * S.wordDensity i b < q * S.wordDensity i a) :
    ∃ v : List (S.Letter i), v.length ≤ J * S.n i ^ 2 ∧
      ratioGap q k (S.wordDensity i a) (S.wordDensity i b) ≤
      ratioCost q k (S.wordDensity i a) (S.wordDensity i b)
        (S.wordDensity i (a ++ (v ++ a))) (S.wordDensity i (b ++ (v ++ (a ++ b)))) := by
  unfold wordDensity at hk
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right (S.real_size_pos i)] at hk
  obtain ⟨v, hv, he⟩ := hcomp.ratio_witness hq a b k hk.le
  refine ⟨v, hv, ?_⟩
  unfold ratioGap ratioCost wordDensity
  convert div_le_div_of_nonneg_right he (sq_nonneg (S.n i : ℝ)) using 1 <;> ring

theorem stable_ratio_gap {S : Sequence.{u}} {a b : (i : ℕ) → List (S.Letter i)}
    {x z : ℝ} (hx : Tendsto (fun i => S.wordDensity i (a i)) atTop (𝓝 x))
    (hz : Tendsto (fun i => S.wordDensity i (b i)) atTop (𝓝 z))
    (hc : ∀ᶠ i in atTop, (S.A i).StronglyConnected)
    (hs : S.StableReturns a b x z) (k J : ℕ)
    (hk : (k : ℝ) * z < (1 - (1 / 2 : ℝ) ^ J) * x) :
    ratioGap (1 - (1 / 2 : ℝ) ^ J) k x z ≤ 0 := by
  let q := 1 - (1 / 2 : ℝ) ^ J
  have hq : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  let X (i : ℕ) := S.wordDensity i (a i)
  let Z (i : ℕ) := S.wordDensity i (b i)
  let Good (i : ℕ) := (S.A i).StronglyConnected ∧ (k : ℝ) * Z i < q * X i
  have hg : ∀ᶠ i in atTop, Good i :=
    hc.and ((hz.const_mul (k : ℝ)).eventually_lt (hx.const_mul q) hk)
  have he (i : ℕ) : ∃ v : List (S.Letter i), v.length ≤ J * S.n i ^ 2 ∧
      (Good i → ratioGap q k (X i) (Z i) ≤ ratioCost q k (X i) (Z i)
        (S.wordDensity i (a i ++ (v ++ a i)))
        (S.wordDensity i (b i ++ (v ++ (a i ++ b i))))) := by
    by_cases hi : Good i
    · obtain ⟨v, hv, ht⟩ := S.normalized_witness i (a i) (b i) q J k hq
        (hi.1.block_comparison J) hi.2
      exact ⟨v, hv, fun _ => ht⟩
    · exact ⟨[], Nat.zero_le _, fun h => (hi h).elim⟩
  choose v hlen hcost using he
  obtain ⟨hxa, hzb⟩ := hs J v hlen
  have hgap := ((hx.const_mul q).sub (hz.const_mul (k : ℝ))).mul
    ((hz.const_mul ((k : ℝ) + 1)).sub hx)
  have hlim := (((hx.const_mul q).mul (hz.sub hzb)).add (hz.mul (hx.sub hxa))).const_mul
    ((k : ℝ) + 1)
  have hle := le_of_tendsto_of_tendsto hgap hlim (hg.mono fun i hi => hcost i hi)
  simp only [sub_self, mul_zero, add_zero] at hle
  exact hle

/-- The limiting quotient is a positive integer if both limits are positive. -/
theorem integer_ratio {S : Sequence.{u}} {a b : (i : ℕ) → List (S.Letter i)}
    {x z : ℝ} (hx0 : 0 < x) (hz0 : 0 < z)
    (hx : Tendsto (fun i => S.wordDensity i (a i)) atTop (𝓝 x))
    (hz : Tendsto (fun i => S.wordDensity i (b i)) atTop (𝓝 z))
    (hc : ∀ᶠ i in atTop, (S.A i).StronglyConnected)
    (hs : S.StableReturns a b x z) :
    ∃ k : ℕ, 0 < k ∧ x = k * z := by
  let k := ⌊x / z⌋₊
  have hle : (k : ℝ) * z ≤ x := (le_div_iff₀ hz0).mp (Nat.floor_le (by positivity))
  have hlt : x < ((k : ℝ) + 1) * z := (div_lt_iff₀ hz0).mp (Nat.lt_floor_add_one _)
  have heq : x = k * z := by
    by_contra hn
    have hg : (k : ℝ) * z < x := lt_of_le_of_ne hle (Ne.symm hn)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
    have hlim : Tendsto (fun J : ℕ => (1 - (1 / 2 : ℝ) ^ J) * x) atTop (𝓝 x) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const x
    obtain ⟨J, hJ⟩ := (hlim.eventually (lt_mem_nhds hg)).exists
    have hgap := stable_ratio_gap hx hz hc hs k J hJ
    exact not_lt_of_ge hgap (mul_pos (sub_pos.mpr hJ) (sub_pos.mpr hlt))
  refine ⟨k, ?_, heq⟩
  by_contra! hk
  rw [show k = 0 by omega, Nat.cast_zero, zero_mul] at heq
  exact hx0.ne' heq

end Cerny.Sequence
