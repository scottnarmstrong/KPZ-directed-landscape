module

public import KPZDirectedLandscape.Frozen.Defs.R4up
public import PathLaws.Frozen.DL.Headline.DirectedLandscapeDomain
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

/-! A-K4 frozen definition (D-K4). -/

public section

open MeasureTheory

namespace KPZIdentification

open KPZDirectedLandscape PathLaws.DL.Draft

/-- The coordinate change from the field space's `(x, s, y, t)` (start `x` at time `s`, end `y`
at time `t`) to the Dauvergne–Ortmann–Virág domain's `![x, y, s, t]`. -/
@[expose] def r4upToDOV : C(R4up, DirectedLandscapeDomain) where
  toFun p := ⟨![p.1.1, p.1.2.2.1, p.1.2.1, p.1.2.2.2], by simpa using p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;> fun_prop

end KPZIdentification

end
