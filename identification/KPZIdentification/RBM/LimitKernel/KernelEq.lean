module

public import KPZIdentification.RBM.LimitKernel.Defs
public import KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel
import KPZIdentification.RBM.LimitKernel.AiryProfile
import KPZIdentification.RBM.LimitKernel.HitKernel
import KPZDirectedLandscape.KPZFixedPoint.Recenter.Rightmost
import Mathlib.MeasureTheory.Group.Integral

/-!
# NQR's kernel (3.1) is MQR's extended kernel, transposed and reflected

For a one-sided finite wedge, `K^FP_t(x_i,u;x_j,u') = K^MQR(x_j,−u';x_i,−u)`, where `K^MQR` is the
host's frozen `mqrExtendedKernel` (MQR (4.5) split at zero). The reflection `u ↦ −u` turns
NQR's `χ̄_{−a}` into MQR's `χ_a`; the transposition does not change Fredholm minors.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace KPZIdentification.RBM.LimitKernel

open KPZDirectedLandscape

theorem nqrLimitKernel_eq_mqrExtendedKernel {m : ℕ} (h : FiniteWedge)
    (hh : ∀ y : h.sites, y.val ≤ 0) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ) (hx : StrictMono x)
    (p q : Fin m × ℝ) :
    nqrLimitKernel h t x p q = mqrExtendedKernel h t x hx (q.1, -q.2) (p.1, -p.2) := by
  unfold nqrLimitKernel mqrExtendedKernel orderedHeat
  congr 1
  · simp_rw [nqrEpiHitKernel_eq_hittingAiryKernel, nqrAiryOp_eq_airyKernel,
      KPZFixedPoint.mqrHeightIntegrand_eq_left_of_nonpos h hh]
    rw [← integral_neg_eq_self (fun z => hittingAiryKernel h true t (-x q.1) z (-q.2) *
      airyKernel t (x p.1) z (-p.2)) volume]
    congr 1
    funext z
    ring
  · by_cases hlt : q.1 < p.1
    · rw [dite_eq_left (hx hlt), dite_eq_left hlt]
      unfold heatKernel
      congr 3
      ring
    · rw [dite_eq_right (fun h' => hlt (hx.lt_iff_lt.mp h')), dite_eq_right hlt]

end KPZIdentification.RBM.LimitKernel

end
