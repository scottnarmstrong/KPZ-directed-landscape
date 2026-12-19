module

public import KPZIdentification.Frozen.Defs.DovToField
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The coordinate change of A-K4 is Borel measurable, so `dovFieldLaw` is a genuine pushforward. -/

public section

namespace KPZIdentification

theorem measurable_dovToField : Measurable dovToField :=
  dovToField.continuous.measurable

end KPZIdentification

end
