module

public import Cerny.CorrectionKernelUnits

/-!
# Case B, Part 8. Thresholds and error bounds

All errors are measured in the same unit, avoiding any limit
interchange with the selections of charts and laws.
-/

@[expose] public section
noncomputable section

namespace Cerny.Margin

variable {s χ δ k H H₀ γ ζ : ℝ} {N n b : ℕ}

/-- B7.4.12. Reserves for the signed error in the final readout. -/
theorem Base.reading (h : Base s N n) (hχ : Low s (-1) χ)
    (hδ : Up s (-1000) δ) (hγ : Up s (-1000) γ) :
    Up s (-40) (readingError χ δ γ (s ^ (-50 : ℤ)) (9*s) (2 * s ^ (4 : ℤ))) := by
  have hb := (Up.two h.two).mul (Up.power h.two 4)
  have ht := Up.power h.two (-50)
  have h₁ := (ht.mul (hb.add h.mask)).div hχ
  have h₂ := hb.mul (((hγ.add ht).add hδ).div hχ)
  exact (h₁.add h₂).mono (by decide)

/-- B8.2.30. The change in the shifted kernel after thresholding. -/
theorem Base.shift (h : Base s N n) (hχ : Low s (-1) χ)
    (hk : Up s 1 k) (hH : Up s 2 H) (hζ : Up s (-1000) ζ) :
    Up s (-45) (shiftError k H χ (s ^ (-50 : ℤ)) (s ^ (-200 : ℤ)) ζ) := by
  have hx := Up.power h.two (-50)
  have hy := hk.div ((Low.power h.two (-200)).pow 2)
  have hz := hy.mul (hk.mul (hζ.mul (hH.div hχ)))
  exact (((Up.two h.two).mul (hx.add hz)).add hx).mono (by decide)

/-- B8.4.17. A single bound on the combined score error. -/
theorem Base.score (h : Base s N n) {Y η : ℝ}
    (hχ : Low s (-1) χ) (hk : Up s 1 k) (hH : Up s 2 H)
    (h₀ : Up s 1 H₀) (hζ : Up s (-1000) ζ) (hb : Low s 1000 b)
    (hη : Up s (-40) η) (hY : Up s (N - 575) Y) :
    Up s (-20) (scoreError (rounded s 5) (H₀ / χ)
      (shiftError k H χ (s ^ (-50 : ℤ)) (s ^ (-200 : ℤ)) ζ)
      (η + (H + 1) / χ * (Y * s ^ (-(N:ℤ)+2))) (2 * rounded s 5 * s ^ (-50 : ℤ)) b) := by
  have ht := Up.two h.two
  have hp := h.shift hχ hk hH hζ
  have hi := (hH.add (Up.one h.two)).div hχ
  have he := hη.add (hi.mul (hY.mul (Up.power h.two (-(N:ℤ)+2))))
  have ha := (ht.mul h.mass).mul (Up.power h.two (-50))
  have hu := h.mass.mul (h.mass.mul (ht.mul (((h₀.div hχ).div hb).add (ht.mul hp))))
  have hv := ht.mul (h.mass.mul ((he.add hp).add (he.add ha)))
  exact (hu.add hv).mono (by omega)

/-- B8.1. A fresh origin still has enough available choices after all omissions. -/
theorem Base.open_gap (h : Base s N n) {j t : ℕ}
    (hj : Up s (N - 95) j) (ht : Up s (N - 570) t) :
    SelectionGap (rounded s 5) j t (s ^ (-(N:ℤ)+2)) (s ^ (-60 : ℤ)) (s ^ (-50 : ℤ)) := by
  have ha := Up.power h.two (-(N:ℤ)+2)
  have hd := Up.power h.two (-60)
  have hr := h.small (h.mass.mul (hd.add (hj.mul ha))) (by omega)
  have hh := half_low h.two (x := 1 - rounded s 5 * (s ^ (-60 : ℤ) + j * s ^ (-(N:ℤ)+2)))
    (by linarith only [hr])
  exact (h.mass.mul (ht.mul ha)).lt (hh.mul (Low.power h.two (-50))) (by omega)

end Cerny.Margin
