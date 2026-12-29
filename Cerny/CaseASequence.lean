module

public import Cerny.CaseB
public import Cerny.CorrectionScaleResult

/-!
# Case A. Keeping the profile and chart on one sequence

Choose the loss-profile subsequence before the exponent of an S2
observation. Later subsequences retain all the loss limits.
-/

@[expose] public section
noncomputable section

open Filter

namespace Cerny

universe u

variable {S : Sequence.{u}} {φ : ℕ → ℕ}

def Sequence.RankProfile.subseq (P : S.RankProfile) (hφ : StrictMono φ) :
    (S.subseq φ hφ).RankProfile where
  power := P.power
  cubic := P.cubic
  tendsto_power p := (P.tendsto_power p).comp hφ.tendsto_atTop
  tendsto_cubic j := (P.tendsto_cubic j).comp hφ.tendsto_atTop

def Sequence.ProfileDrop.subseq (D : S.ProfileDrop) (hφ : StrictMono φ) :
    (S.subseq φ hφ).ProfileDrop where
  record := D.record.subseq hφ
  strict i := D.strict (φ i)
  profile := D.profile.subseq hφ
  ζ := D.ζ
  ζ_pos := D.ζ_pos
  p := D.p
  q := D.q
  x := D.x
  z := D.z
  k := D.k
  left_lt := D.left_lt
  ordered := D.ordered
  right_lt := D.right_lt
  first := D.first
  last := D.last
  pos := D.pos
  drop := D.drop
  two_le := D.two_le
  multiple := D.multiple
  C := D.C
  C_ge := D.C_ge
  terminalWord i := D.terminalWord (φ i)
  terminalPrice i := D.terminalPrice (φ i)
  terminalCost := Tendsto.comp D.terminalCost hφ.tendsto_atTop
  terminalRank := D.terminalRank.comp hφ.tendsto_atTop

namespace Scale

variable {D : S.ProfileDrop} {q : (i : ℕ) → Point (S.Letter i)}
    {ρ : ℝ} {α : ℝ → ℝ}

theorem Routed.subseq (c : Routed D q ρ) (hφ : StrictMono φ) :
    Routed (D.subseq hφ) (fun j => q (φ j)) ρ :=
  ⟨⟨c.positive, hφ.tendsto_atTop.eventually c.good,
    fun h hh => hφ.tendsto_atTop.eventually (c.short h hh),
    c.density.comp hφ.tendsto_atTop⟩, hφ.tendsto_atTop.eventually c.route⟩

theorem TimeProfile.on_selected (h : TimeProfile D q ρ φ α) :
    TimeProfile (D.subseq h.strict) (fun j => q (φ j)) ρ id α :=
  ⟨strictMono_id, h.monotone, h.loss, h.time⟩

end Scale

/-- First and last open plateaux with all loss limits on one sequence. -/
structure CaseASequence (S : Sequence.{u}) where
  D : S.ProfileDrop
  exact_first : D.p = D.firstEnd
  ρ : ℝ
  q : (i : ℕ) → Scale.Point (S.Letter i)
  α : ℝ → ℝ
  routed : Scale.Routed D q ρ
  times : Scale.TimeProfile D q ρ id α

def CaseASequence.subseq (A : CaseASequence S) (hφ : StrictMono φ) :
    CaseASequence (S.subseq φ hφ) where
  D := A.D.subseq hφ
  exact_first := A.exact_first
  ρ := A.ρ
  q i := A.q (φ i)
  α := A.α
  routed := A.routed.subseq hφ
  times := ⟨strictMono_id, A.times.monotone, fun h =>
    (A.times.loss h).comp hφ.tendsto_atTop, A.times.time⟩

theorem caseASequence_of_not_uniformSubcubic (h : ¬ UniformSubcubic.{u}) :
    ∃ S : Sequence.{u}, Nonempty (CaseASequence S) := by
  obtain ⟨S, ⟨D⟩⟩ := profileDrop_of_not_uniformSubcubic h
  obtain ⟨ρ, q, i, α, hr, ht⟩ := Scale.physical_times D.extended
  exact ⟨S.subseq i ht.strict, ⟨⟨D.extended.subseq ht.strict, rfl, ρ,
    fun j => q (i j), α, hr.subseq ht.strict, ht.on_selected⟩⟩⟩

end Cerny
