module

public import Cerny.RatioTwoResult
public import Cerny.RecordsMarkResult

/-!
# Physical ratio two. Exclusion on the common Case A sequence

The integer ratio refers to the open plateaux above two. Combined
with marker amplification, the common-neighbour bound rules out two.
-/

@[expose] public section

namespace Cerny.RatioTwo

universe u

theorem exclude {S : Sequence.{u}} (P : CaseASequence S) : 3 ≤ P.D.k :=
  exclude_of_lists P (fun _ _ _ _ _ h hβ _ hz hz' ht hu _ hs hs' hgap =>
    h.lists hβ hz hz' ht hu hs hs' hgap)

end Cerny.RatioTwo
