module

public import Cerny.LocalDrop
public import Cerny.LocalPhase
public import Cerny.LocalSeed
public import Cerny.CorrectionLocal

/-!
# Part 9. Local price exclusion and physical rank drop

This combines the localized selector, the seed with its additional
terminal cost bound, and the truncated optimizer at the target time.
Both statements are uniform over every finite alphabet.
-/

@[expose] public section

namespace Cerny.Local

universe u

theorem exclusion : Exclusion.{u} :=
  exclusion_of_bounds phase (correction_of_seed eventually_seed)

theorem drop : Drop.{u} :=
  drop_of_exclusion exclusion

end Cerny.Local
