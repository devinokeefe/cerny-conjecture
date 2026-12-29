module

public import Cerny.RowanRatioLimit

/-!
# Rowan. Integer ratio without the short-return estimate

Only o(n) loss in the individual mixer and o(1) error in its
single-state law are needed. This allows the lemma to be used before
a constant plateau is known.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.First

open Stat Filter
open scoped Topology

universe u

variable {S : Sequence.{u}} {x y p Q : ℝ}
    {a w : (i : ℕ) → List (S.Letter i)} {G : (i : ℕ) → Draw (S.Letter i)}
    {B d : ℕ → ℕ} {ρ : ℕ → ℝ}

theorem integer_raw (hx : 0 < x) (hy : 0 < y) (hQ : p < Q)
    (ha : Tendsto (fun i => S.wordDensity i (a i)) atTop (𝓝 x))
    (hg : ∀ᶠ i in atTop, Route (S.A i) ((S.A i).fullImage (a i)) (G i) (B i) (d i) (ρ i) ∧
      (B i:ℝ) ≤ (S.n i:ℝ)^p)
    (hd : Tendsto (fun i => (d i:ℝ) / S.n i) atTop (𝓝 0))
    (hρ : Tendsto ρ atTop (𝓝 0)) (hw : S.InteriorPrice Q w)
    (hy' : Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 y))
    (hl : Tendsto (fun i => ((w i).length : ℝ) / (S.n i:ℝ)^Q) atTop (𝓝 0)) :
    ∃ k : ℕ, 1 ≤ k ∧ x = k*y := by
  rcases real_gap (div_pos hx hy) with ⟨k, hk, he⟩ | ⟨δ, hδ, hgap⟩
  · exact ⟨k, hk, (div_eq_iff hy.ne').mp he.symm⟩
  have hr := rank_ratio ha hy hy'
  have hc := cost_zero hQ (hg.mono fun _ hi => hi.2)
  have ht := ((hd.const_mul 2).add
    (((hr.mul (hl.add hc)).add (ha.mul hρ)).const_mul 2)).add (hr.sub_const (x/y)).abs
  simp only [add_zero, mul_zero, sub_self, abs_zero] at ht
  have bad : δ*y ≤ 0 := by
    apply le_of_tendsto_of_tendsto (hy'.const_mul δ) ht
    filter_upwards [hg] with i hi
    have hn := S.real_size_pos i
    have hbound := hi.1.ratio_gap rfl (by positivity : 0 ≤ (S.n i:ℝ)^(1-Q)) (hw i) hgap
    rw [mul_assoc (_ / _) _, cost_identity hn] at hbound
    unfold Sequence.wordDensity
    change δ * (((S.A i).rank (w i):ℝ) / S.n i) ≤ _
    unfold DFA.rank at hbound ⊢
    convert div_le_div_of_nonneg_right hbound hn.le using 1 <;> field_simp
  exact (not_lt_of_ge bad (mul_pos hδ hy)).elim

end Cerny.Rowan.First
