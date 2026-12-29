module

public import Cerny.RecordsStopLast
public import Cerny.PhaseFastPair

/-!
# A common selector for all bounded real tests

This uses no small-count or large-count branch assumption.
The selected word has the density of the last open plateau.
-/

@[expose] public section

namespace Cerny.Sequence.ProfileDrop

universe u

theorem selector {S : Sequence.{u}} (D : S.ProfileDrop) :
    Nonempty (Rowan.Selector S D.z) :=
  Rowan.selector_of_pair D fun _ hb =>
    FastPair.eventually_sparse.{u} (half_pos D.pos) hb (by norm_num : (0:ℝ)<1/4)

end Cerny.Sequence.ProfileDrop
