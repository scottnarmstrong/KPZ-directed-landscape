module

public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import KPZIdentification.Frozen.Defs.DovFieldLaw
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import KPZIdentification.DZ.Uniqueness.Main
import KPZIdentification.Existence.Assembly.Main
import KPZIdentification.RBM.KernelLimit.Holds

/-! Provider for `KPZIdentification.isDLLaw_iff_eq_dovFieldLaw` (A-K4).

* Existence: the Dauvergne–Ortmann–Virág law has the Matetski–Quastel–Remenik finite-wedge
  marginals (`Existence.Assembly.marginalFact_of_kernelConvergence`, from the Nica–Quastel–Remenik
  formula for Brownian last-passage percolation and its kernel limit).
* Uniqueness: Dauvergne–Zhang (`DZ.isDLLaw_iff_eq_dovFieldLaw_of_marginalFact`). -/

public section

open MeasureTheory

namespace KPZIdentification.Provider

open KPZDirectedLandscape PathLaws.DL.Draft

theorem isDLLaw_iff_eq_dovFieldLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    (hP : IsDirectedLandscapeLaw P) (μ : FieldLaw) : IsDLLaw μ ↔ μ = dovFieldLaw P :=
  DZ.isDLLaw_iff_eq_dovFieldLaw_of_marginalFact P hP
    (Existence.Assembly.marginalFact_of_kernelConvergence
      RBM.KernelLimit.nqrRbmKernelConvergence_holds P hP) μ

end KPZIdentification.Provider

end
