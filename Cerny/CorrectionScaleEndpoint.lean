module

public import Cerny.CorrectionBand

/-!
# S1. Extending the observation interval to its true first endpoint

The original profile data specify a nonempty initial open interval.
Keeping the entire profile unchanged, enlarge this interval as far
as possible, and move the last open interval's lower endpoint inward.
No assertion about the value at the drop itself is needed.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sequence.ProfileDrop

universe u

variable {S : Sequence.{u}} (D : S.ProfileDrop)

def initialEnds : Set ℝ := {r : ℝ | D.profile.ConstantOn 2 r D.x}

def firstEnd : ℝ := sSup D.initialEnds

theorem initial_nonempty : D.initialEnds.Nonempty := ⟨D.p, D.first⟩

theorem initial_le {r : ℝ} (hr : r ∈ D.initialEnds) : r ≤ D.q := by
  by_contra! h
  obtain ⟨t, ht, hu⟩ := exists_rat_btwn (lt_min h D.right_lt)
  have h₁ := (show D.profile.ConstantOn 2 r D.x from hr) t
    ((D.left_lt.trans D.ordered).trans ht) (lt_min_iff.mp hu).1
  have h₂ := D.last t ht (lt_min_iff.mp hu).2
  exact D.drop.ne (h₂.symm.trans h₁)

theorem initial_bdd : BddAbove D.initialEnds := ⟨D.q, fun _ hr => D.initial_le hr⟩

theorem le_firstEnd : D.p ≤ D.firstEnd := le_csSup D.initial_bdd D.first

theorem firstEnd_le : D.firstEnd ≤ D.q := csSup_le D.initial_nonempty (fun _ hr => D.initial_le hr)

theorem firstEnd_constant : D.profile.ConstantOn 2 D.firstEnd D.x := by
  intro t ht ht'
  obtain ⟨r, hr, htr⟩ : ∃ r ∈ D.initialEnds, (t:ℝ) < r := by
    by_contra! hg
    exact ht'.not_ge (csSup_le D.initial_nonempty hg)
  exact (show D.profile.ConstantOn 2 r D.x from hr) t ht htr

theorem firstEnd_maximal {r : ℝ} (h : D.profile.ConstantOn 2 r D.x) : r ≤ D.firstEnd :=
  le_csSup D.initial_bdd h

/-- Every rational observation strictly to the right of this endpoint
has strictly lower limiting density. -/
theorem power_lt_after {r : ℚ} (h : D.firstEnd < (r:ℝ)) : D.profile.power r < D.x := by
  by_contra! hle
  apply h.not_ge
  apply D.firstEnd_maximal
  intro t ht ht'
  have hlow := hle.trans (D.profile.power_antitone (show t ≤ r by exact_mod_cast ht'.le))
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (lt_min D.left_lt ht)
  have he := D.first a ha (lt_min_iff.mp hat).1
  have hhigh := D.profile.power_antitone
    (show a ≤ t by exact_mod_cast (lt_min_iff.mp hat).2.le)
  exact le_antisymm (hhigh.trans_eq he) hlow

/-- A reparameterization with exactly the same sequence, profile,
endpoint densities, integer ratio, and terminal minimizers. -/
def extended : S.ProfileDrop :=
  { D with
    p := D.firstEnd
    q := (D.q + 3)/2
    left_lt := D.left_lt.trans_le D.le_firstEnd
    ordered := by linarith only [D.firstEnd_le, D.right_lt]
    right_lt := by linarith only [D.right_lt]
    first := D.firstEnd_constant
    last := fun t ht hr => D.last t (by linarith only [ht, D.right_lt]) hr }

@[simp] theorem extended_first : D.extended.p = D.firstEnd := rfl
@[simp] theorem extended_profile : D.extended.profile = D.profile := rfl
@[simp] theorem extended_left : D.extended.x = D.x := rfl
@[simp] theorem extended_right : D.extended.z = D.z := rfl
@[simp] theorem extended_ratio : D.extended.k = D.k := rfl

theorem extended_drop (r : ℚ) (hr : D.extended.p < (r:ℝ)) :
    D.extended.profile.power r < D.extended.x :=
  D.power_lt_after hr

end Cerny.Sequence.ProfileDrop
