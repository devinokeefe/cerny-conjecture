module

public import Cerny.CaseASequence
public import Mathlib.Data.Nat.Prime.Defs

/-! # Interior levels for a prime physical ratio -/

@[expose] public section
noncomputable section

namespace Cerny.CaseASequence

universe u

variable {S : Sequence.{u}} (P : CaseASequence S)

/-- A prime ratio admits only one interior drop. Its value at the
endpoint itself does not enter the argument. -/
theorem prime_last (hk : Nat.Prime P.D.k) :
    P.D.profile.ConstantOn P.D.p 3 P.D.z := by
  intro r hp hu
  obtain ⟨s, hs, hs'⟩ := exists_between P.D.left_lt
  obtain ⟨t, ht, ht', hm⟩ := P.D.profile.exists_regular_between hp
  obtain ⟨w, hw, hw'⟩ := exists_between (max_lt P.D.right_lt hu)
  obtain ⟨hw₁, hw₂⟩ := max_lt_iff.mp hw
  have hlast := P.D.last.regular hw₁ hw'
  obtain ⟨i, _, he⟩ := P.D.profile.ratio_of_regular P.D.record
    hs.le (hs'.trans ht).le (ht'.trans hu) (P.D.first.regular hs hs') hm
  obtain ⟨j, _, he'⟩ := P.D.profile.ratio_of_regular P.D.record
    ((hs.trans hs').trans ht).le (ht'.trans hw₂).le hw' hm hlast
  have hprod : P.D.k = i*j := by
    apply Nat.cast_injective (R := ℝ)
    apply mul_right_cancel₀ P.D.pos.ne'
    rw [← P.D.multiple, he, he', Nat.cast_mul, mul_assoc]
  have hj : j = 1 := by
    rcases hk.eq_one_or_self_of_dvd j ⟨i, hprod.trans (Nat.mul_comm i j)⟩ with h|h
    · exact h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ht
    have hd := P.D.power_lt_after (P.exact_first.symm.trans_lt hq)
    rw [h, ← P.D.multiple] at he'
    exact False.elim (hd.not_ge (he'.symm.trans_le (hm.le_power hq')))
  rw [hj, Nat.cast_one, one_mul] at he'
  exact le_antisymm ((hm.power_le ht').trans_eq he') (hlast.le_power hw₂)

end Cerny.CaseASequence
