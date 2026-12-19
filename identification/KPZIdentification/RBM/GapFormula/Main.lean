module

public import KPZIdentification.RBM.TasepLimit.Statements
import KPZIdentification.RBM.TasepToRbm.Convergence
import KPZIdentification.RBM.UniformBound.GapFormula
import KPZIdentification.RBM.KernelIdentity.Identity

/-!
# The finite-`N` Fredholm formula for reflected Brownian motions

Nica–Quastel–Remenik (arXiv:2002.02922) Theorems 5.1 and 2.1, with no hypothesis: the TASEP limit
of gap probabilities (`tasepGapTendstoRbm`), the uniform Fredholm limit
(`rbmGapBiorthogonal_of_tasepGapTendstoRbm`) and the kernel identity
(`rbmGapHitting_of_rbmGapBiorthogonal`).
-/

public section

universe u

namespace KPZIdentification.RBM

open TasepLimit

/-- **M2b.** The biorthogonal form (NQR Theorem 5.1). -/
theorem rbmGapBiorthogonal_holds : RbmGapBiorthogonal.{u} :=
  UniformBound.rbmGapBiorthogonal_of_tasepGapTendstoRbm TasepToRbm.tasepGapTendstoRbm

/-- **M2.** The hitting-kernel form (NQR Theorem 2.1). -/
theorem rbmGapHitting_holds : RbmGapHitting.{u} :=
  KernelIdentity.rbmGapHitting_of_rbmGapBiorthogonal rbmGapBiorthogonal_holds

end KPZIdentification.RBM

end
