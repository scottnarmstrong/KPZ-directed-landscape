module

public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import KPZIdentification.Frozen.Defs.DovToField

/-! A-K4 frozen definition (D-K4). -/

public section

open MeasureTheory

namespace KPZIdentification

open KPZDirectedLandscape PathLaws.DL.Draft

/-- The Dauvergne–Ortmann–Virág law carried to the field space. -/
@[expose] noncomputable def dovFieldLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) :
    FieldLaw :=
  P.map dovToField

end KPZIdentification

end
