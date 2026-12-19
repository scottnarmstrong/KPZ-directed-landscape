module

public import KPZIdentification.RBM.Formula.HPoly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# The integral recursion (5.6) of NQR for `h^n_k`

`rbmH` is defined through a polynomial antiderivative; here we check it satisfies NQR (5.6)
literally: `h^n_k(ℓ, z) = ∫_z^{X₀(n−ℓ)} h^n_k(ℓ + 1, y) dy` for `ℓ < k`.
-/

@[expose] public section

open Polynomial

namespace KPZIdentification.RBM.Formula

/-- NQR (5.6): `h^n_k(ℓ, z) = ∫_z^{X₀(n−ℓ)} h^n_k(ℓ + 1, y) dy` for `ℓ < k`. -/
theorem eval_rbmH_eq_integral {X0 : ℕ → ℝ} {n k ℓ : ℕ} (h : ℓ < k) (z : ℝ) :
    (rbmH X0 n k ℓ).eval z = ∫ y in z..X0 (n - ℓ), (rbmH X0 n k (ℓ + 1)).eval y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => (rbmAntideriv (rbmH X0 n k (ℓ + 1))).eval y)
    (fun y _ => by
      simpa only [derivative_rbmAntideriv] using
        (rbmAntideriv (rbmH X0 n k (ℓ + 1))).hasDerivAt y)
    ((rbmH X0 n k (ℓ + 1)).continuous.intervalIntegrable _ _), rbmH_of_lt h]
  simp

end KPZIdentification.RBM.Formula

end
