module

public import Cerny.CorrectionUnits

/-!
# Case B, Part 7. Verified choice of every code cutoff

The exponent reserve is finite. For example, the first truncation
has size at most s^(N−889), and the common omitted set has size
at most s^(N−699).
-/

@[expose] public section
noncomputable section

namespace Cerny.Margin

variable {s χ δ γ H : ℝ} {N n D : ℕ}

/-- B7.4.11. Numerical code hypotheses at a growing base s. -/
theorem Base.code (h : Base s N n) (hχ : 3 / 4 ≤ χ)
    (hδ : Up s (-1000) δ) (hγ : Up s (-1000) γ) (hH : Up s 2 H)
    (hD : Up s (N - 999) D)
    (hacc : Code.accumulated (1 + 2 * H) (2 * H * (9*s)) N + 1 ≤ s ^ (4 : ℤ)) :
    CodeBudget n (2 * D) (rounded s (N-840)) (rounded s (N-900))
      (rounded s (N-770)) (rounded s (N-700)) (rounded s (N-890)) N
      (rounded s (N-690)) (rounded s 5) χ δ γ (s ^ (-50 : ℤ)) (s ^ (-10 : ℤ))
      (s ^ (-2 : ℤ)) H (9*s) (s ^ (4 : ℤ)) := by
  have hn := h.large
  have ht := Up.two h.two
  have ho := Up.one h.two
  have hB := Up.power h.two 4
  have hθ := Up.power h.two (-50)
  have hζ := Up.power h.two (-10)
  have hκ := Up.power h.two (-2)
  have hdu := (Up.ntwo h.two).nmul hD
  have hP := rounded_up h.two (N - 900) (by omega)
  have hm := rounded_up h.two (N - 890) (by omega)
  have hJ := rounded_up h.two (N - 840) (by omega)
  have hQ := rounded_up h.two (N - 770) (by omega)
  have hU := rounded_up h.two (N - 700) (by omega)
  have he := h.cardinal.mul ((ht.mul hγ).mul (ht.mul hH))
  have ht' := Low.power h.two (-50)
  have hz' := Low.power h.two (-10)
  refine ⟨hδ.nonneg, hγ.nonneg, ht'.pos, hz'.pos, hκ.nonneg,
    hH.nonneg, h.mask.nonneg, hB.nonneg, ?_, ?_, ?_, ?_, hacc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hχ, h.small hθ (by decide), h.small hδ (by decide)]
  · exact hdu.le ((rounded_low h.two _).mul ht') (by omega)
  · exact (hP.add he).le ((rounded_low h.two _).mul (Low.power h.two (-2))) (by omega)
  · exact ((h.cardinal.pow 2).mul (hκ.pow N)).le (Low.one h.two) (by omega)
  · have hdim := (h.constant.nmul (hm.nadd (Up.none h.two))).add ho
    exact (hdim.mul ((hB.add h.mask).pow 2)).le
      ((rounded_low h.two _).mul (hz'.pow 2)) (by omega)
  · exact (hdu.add (hJ.mul hH)).le ((rounded_low h.two _).mul ht') (by omega)
  · exact (((hζ.add ((ht.mul hγ).mul hB)).mul hH).add hζ).lt (Low.one h.two) (by decide)
  · exact (hdu.add ((hJ.nadd hQ).mul hH)).le ((rounded_low h.two _).mul ht') (by omega)
  · exact (ht.mul (hU.add he)).le (rounded_low h.two _) (by omega)
  · exact (ht.mul hB).le (rounded_low h.two _) (by decide)

end Cerny.Margin
