module

public import Cerny.CorrectionScoreUnits
public import Cerny.CorrectionCutoffs

/-!
# Case B, Part 8. Common parameters for the exact extension

The score bound and the selection gap use independent reserves.
-/

@[expose] public section
noncomputable section

namespace Cerny.Margin

variable {s χ δ k H H₀ γ ζ : ℝ} {N n b F r D T L : ℕ}

/-- B8.4.18. A full extension budget for the same cutoff choices as the code. -/
theorem Base.extension (h : Base s N n) (hχ : 3 / 4 ≤ χ)
    (hk : Up s 1 k) (hH : Up s 2 H) (h₀ : Up s 1 H₀)
    (hδ : Up s (-1000) δ) (hγ : Up s (-1000) γ)
    (hζ : Up s (-1000) ζ) (hr : Low s (N-1) r) (hb : Low s 1000 b)
    (hD : Up s (N-999) D) (hL : ((rounded s 5)^2 + 2) * L ≤ T) (hF : n ≤ F) :
    ExtensionBudget n r D (rounded s (N-700)) (rounded s (N-690) + 1) (rounded s 5)
      (rounded s (N-580)) (rounded s (N-100)) T L b F
      χ δ k H H₀ (k + s ^ (-990 : ℤ)) (s ^ (-980 : ℤ))
      (s ^ (-200 : ℤ)) (s ^ (-50 : ℤ)) ζ (s ^ (-(N:ℤ)+2)) (s ^ (-60 : ℤ)) (s ^ (-50 : ℤ))
      (readingError χ δ γ (s ^ (-50 : ℤ)) (9*s) (2 * s ^ (4 : ℤ))) ((H + 1) / χ) := by
  have hn := h.large
  have hx := half_low h.two (x := χ) (by linarith only [hχ])
  have hη := h.reading hx hδ hγ
  have hd := (rounded_up h.two (N-690) (by omega)).nadd (Up.none h.two)
  have hU := rounded_up h.two (N-700) (by omega)
  have hΔ := rounded_up h.two (N-580) (by omega)
  have hJ := rounded_up h.two (N-100) (by omega)
  have hY : Up s (N-575) ((rounded s (N-700) + rounded s (N-580) : ℕ) : ℝ) :=
    (hU.nadd hΔ).mono (by omega)
  have ht := Up.ntwo h.two
  have hf : Up s 1 ((4:ℕ):ℝ) :=
    Up.base_bound h.two (Nat.cast_nonneg _) (by norm_num; linarith only [h.room])
  have hc : Up s (N-675) (transportCost D (rounded s (N-690) + 1) (rounded s 5)) :=
    ((hf.nmul hD).nadd ((ht.nmul hd).nmul (ht.nmul h.mass))).mono (by omega)
  have hκ := hk.add (Up.power h.two (-990))
  have hξ := Low.power h.two (-50)
  refine ⟨Nat.cast_lt.mp (h.mass.lt hr (by omega)), hL, ?_, Nat.cast_pos.mp hb.pos,
    hF, (Up.power h.two _).nonneg, (Low.power h.two _).pos, hξ.pos.le, hη.nonneg, h₀.nonneg,
    ((hH.add (Up.one h.two)).div hx).nonneg, hκ.nonneg, (Low.power h.two _).pos,
    hξ.pos, hζ.nonneg, ?_, ?_, ?_, ?_⟩
  · exact ((Up.two h.two).mul hδ).le hx (by decide)
  · exact hc.le ((rounded_low h.two _).mul (Low.power h.two (-60))) (by omega)
  · have hv := ((Up.two h.two).mul (Up.power h.two (-200))).mul hκ
    exact (h.cardinal.mul (hv.add (Up.power h.two (-980)))).le
      ((rounded_low h.two _).mul hξ) (by omega)
  · exact h.open_gap ((hY.nadd ((ht.nmul hD).nadd hJ)).mono (by omega))
      ((hc.nadd hY).mono (by omega))
  · have hg := h.score hx hk hH h₀ hζ hb hη hY
    exact ((hd.nadd hY).add (h.cardinal.mul hg)).lt hr (by omega)

end Cerny.Margin
