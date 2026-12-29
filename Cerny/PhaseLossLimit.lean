module

public import Cerny.PhaseLossEstimate

/-!
# S1. Logarithmic physical time bounds

All comparisons use the same sequence of chart words. The exponents
at which limits are assumed can be chosen after fixing that sequence.
The two endpoint bounds require no convergence at a third exponent.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny.Scale.Common

universe u

variable {S : Sequence.{u}} {D : S.ProfileDrop}
    {q : (j : ℕ) → Point (S.Letter j)} {ρ a b h k : ℝ} (c : Common D q ρ)

include c

theorem eventually_lower (hh : 2 < h) :
    ∀ᶠ j in atTop, ρ ≤ (q j).logLoss (S.A j) h := by
  filter_upwards [c.good, c.short h hh, S.grows.eventually (eventually_gt_atTop 1)]
    with j g hb hn
  exact g.log_lower (by exact_mod_cast hn) hb

theorem eventually_compare (hh : 2 < h) (hk : h ≤ k) (hp : k < D.p) :
    ∀ᶠ j in atTop, k + 1 - (q j).logLoss (S.A j) k ≤
      h + 1 - (q j).logLoss (S.A j) h + Real.log 80 / Real.log (S.n j) := by
  filter_upwards [c.good, c.short h hh, c.small (hh.trans_le hk) hp,
    S.grows.eventually (eventually_gt_atTop 1)] with j g hb hs hn
  exact g.log_compare (by exact_mod_cast hn) hb hk (by linarith only [hh, hk]) hs

variable {I : Type*} {l : Filter I} [l.NeBot] {i : I → ℕ}

omit c [l.NeBot] in
lemma error_vanishes (S : Sequence.{u}) (hi : Tendsto i l atTop) :
    Tendsto (fun j => Real.log 80 / Real.log (S.n (i j))) l (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp (S.size_tendsto.comp hi))

/-- S1.14. Nonincrease of the time exponent at any two limiting points. -/
theorem time_compare (hh : 2 < h) (hk : h ≤ k) (hp : k < D.p) (hi : Tendsto i l atTop)
    (ha : Tendsto (fun j => (q (i j)).logLoss (S.A (i j)) h) l (𝓝 a))
    (hb : Tendsto (fun j => (q (i j)).logLoss (S.A (i j)) k) l (𝓝 b)) :
    k + 1 - b ≤ h + 1 - a := by
  have ht := ((tendsto_const_nhds (x := h + 1)).sub ha).add (error_vanishes S hi)
  rw [add_zero] at ht
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := k + 1)).sub hb) ht
    (hi.eventually (c.eventually_compare hh hk hp))

/-- S1.15. The upper time endpoint uses only the lower bound on the
reference drop and comparisons at arbitrarily small positive increments. -/
theorem time_upper (hh : 2 < h) (hp : h < D.p) (hi : Tendsto i l atTop)
    (ha : Tendsto (fun j => (q (i j)).logLoss (S.A (i j)) h) l (𝓝 a)) :
    h + 1 - a ≤ 3 - ρ := by
  by_contra! hbad
  obtain ⟨k, hk, hk'⟩ := exists_between (lt_min hh
    (by linarith only [hbad] : 2 < h - a + ρ))
  obtain ⟨hkh, hkt⟩ := lt_min_iff.mp hk'
  have hb := (tendsto_const_nhds (x := k + 1 - ρ)).add (error_vanishes S hi)
  rw [add_zero] at hb
  have hle : h + 1 - a ≤ k + 1 - ρ := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := h + 1)).sub ha) hb
    filter_upwards [hi.eventually (c.eventually_compare hk hkh.le hp),
      hi.eventually (c.eventually_lower hk)] with j hx hy
    exact hx.trans (add_le_add (sub_le_sub_left hy _) le_rfl)
  linarith only [hle, hkt]

/-- S1.16. The lower time endpoint uses only that the later physical
loss never exceeds the total number of states. -/
theorem time_lower (hh : 2 < h) (hp : h < D.p) (hi : Tendsto i l atTop)
    (ha : Tendsto (fun j => (q (i j)).logLoss (S.A (i j)) h) l (𝓝 a)) :
    D.p ≤ h + 1 - a := by
  by_contra! hbad
  obtain ⟨k, hk, hk'⟩ := exists_between (max_lt hp hbad)
  obtain ⟨hkh, hkt⟩ := max_lt_iff.mp hk
  have hb := ((tendsto_const_nhds (x := h + 1)).sub ha).add (error_vanishes S hi)
  rw [add_zero] at hb
  have hle : k ≤ h + 1 - a := by
    apply ge_of_tendsto hb
    filter_upwards [hi.eventually (c.eventually_compare hh hkh.le hk')] with j hx
    exact le_trans (by linarith only [(q (i j)).logLoss_le (S.A (i j)) k]) hx
  exact hkt.not_ge hle

end Cerny.Scale.Common
