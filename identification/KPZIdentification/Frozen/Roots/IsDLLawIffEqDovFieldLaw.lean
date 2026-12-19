module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZIdentification.Provider.IsDLLawIffEqDovFieldLaw
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import KPZIdentification.Frozen.Defs.DovFieldLaw
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

/-! A-K4 frozen theorem (D-K4). -/

public section

open MeasureTheory

namespace KPZIdentification

open KPZDirectedLandscape PathLaws.DL.Draft

/-- **A-K4.** A law on fields satisfies `IsDLLaw` exactly when it is the directed landscape of
Dauvergne–Ortmann–Virág, carried to the field space. -/
theorem isDLLaw_iff_eq_dovFieldLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    (hP : IsDirectedLandscapeLaw P) (μ : FieldLaw) : IsDLLaw μ ↔ μ = dovFieldLaw P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZIdentification.Provider.isDLLaw_iff_eq_dovFieldLaw P hP μ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZIdentification

end
-- FROZEN_ANCHOR_SUFFIX_END
