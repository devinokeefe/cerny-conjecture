module

public import Cerny.ThreePulsePay
public import Cerny.ThreePulseProgress
public import Cerny.RecordsTripleClose

/-! # First tree. The early binary code contradicts the singleton pulse -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

universe u

theorem no_markerBase {S : Sequence.{u}} (P : CaseASequence S) : ¬ MarkerBase P :=
  no_marker P progress probe

end Cerny.Triple
