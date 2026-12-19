module

public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZIdentification.Frozen.Defs.R4upToDOV
public import Mathlib.Topology.CompactOpen

/-! A-K4 frozen definition (D-K4). -/

public section

open MeasureTheory

namespace KPZIdentification

open KPZDirectedLandscape PathLaws.DL.Draft

/-- A Dauvergne–Ortmann–Virág landscape read as a field on `R4up`. -/
@[expose] def dovToField : C(C(DirectedLandscapeDomain, ℝ), Field) :=
  ContinuousMap.compRightContinuousMap ℝ r4upToDOV

end KPZIdentification

end
