module

public import PathLaws.LastPassage.BrownianTemporalGridGlobalLimit
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import KPZIdentification.BLPPLandscape.JointLaw
import KPZIdentification.BLPPLandscape.ExpMoment

/-! # DOV Theorem 11.1 coupling for the interpolated fields, with exponential moments

DOV, proof of Theorem 11.1: "if `J_n` converges in distribution to a subsequential limit
`J`, then there is a coupling of the `J_n` and `J` such that in this coupling
`E a^{sup_K |J - J_n|^{3/4}} → 1` for some `a > 1` … by the same reasoning as in Lemma 8.4."
The reasoning of Lemma 8.4 needs uniform stretched-exponential tails for `sup_K |J_n|`,
which DOV obtain from Lemma 11.2 (time increments), Proposition 2.6 (spatial increments),
the one-point tails (Theorem 2.5, Proposition 2.7) and the chaining Lemma 2.8. That tail
bound is the named input `h_rectangle_sup_tail` below; everything else is proved. -/

public section

open MeasureTheory ProbabilityTheory Filter PathLaws PathLaws.DL PathLaws.DL.Draft
open scoped Topology

namespace KPZIdentification.BLPPLandscape

local notation "I" => StrictTimeRectangleIndex
local notation "KP" i => brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)

local instance (i : I) : CompactSpace (KP i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- **DOV Theorem 11.1 (coupling with exponential moments), for the interpolated fields,
conditional on the uniform rectangle tail bound.** Given, for every rectangle of the cover,
eventual uniform tails `C exp(-c t^{3/4})` for the sup norm of the interpolated rescaled
Brownian LPP field (input `h_rectangle_sup_tail`, DOV Lemma 11.2 + Proposition 2.6 + Lemma
2.8), there is a coupling of the directed landscape restrictions and all interpolated fields
in which, on every rectangle, `E a^{sup |J - J_n|^{3/4}} → 1` for some `a > 1`. -/
theorem brownianLPP_interpolant_exponential_coupling_of_inputs {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P)
    (h_rectangle_sup_tail : ∀ i : I, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ t, 0 < t →
        μ {ω | t < ‖brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n ω i‖} ≤
          ENNReal.ofReal (C * Real.exp (-c * t ^ ((3 : ℝ) / 4)))) :
    ∃ ρ : Measure (ℕ → ∀ i : I, C(KP i, ℝ)), IsProbabilityMeasure ρ ∧
      ρ.map (fun x => x 0) =
        ((P.map physicalRestrictions : ProbabilityMeasure (∀ i : I, C(KP i, ℝ))) :
          Measure (∀ i : I, C(KP i, ℝ))) ∧
      (∀ n, ρ.map (fun x => x (n + 1)) =
        (brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW n :
          Measure (∀ i : I, C(KP i, ℝ)))) ∧
      (∀ᵐ x ∂ρ, ∀ i : I, Tendsto (fun n => x (n + 1) i) atTop (𝓝 (x 0 i))) ∧
      ∀ i : I, ∃ a : ℝ, 1 < a ∧
        (∀ᶠ n : ℕ in atTop,
          Integrable (fun x => a ^ (‖x (n + 1) i - x 0 i‖ ^ ((3 : ℝ) / 4))) ρ) ∧
        Tendsto (fun n => ∫ x, a ^ (‖x (n + 1) i - x 0 i‖ ^ ((3 : ℝ) / 4)) ∂ρ) atTop (𝓝 1) := by
  obtain ⟨ρ, hρ, h0, hmarg, hconv⟩ := brownianLPP_interpolant_coupling μ W hW hind P hP
  refine ⟨ρ, hρ, h0, hmarg, hconv, ?_⟩
  intro i
  obtain ⟨C, c, hC, hc, htail⟩ := h_rectangle_sup_tail i
  have hUm : ∀ n, Measurable (fun x : ℕ → ∀ i : I, C(KP i, ℝ) => x (n + 1) i) :=
    fun n => (measurable_pi_apply i).comp (measurable_pi_apply (n + 1))
  have hVm : Measurable (fun x : ℕ → ∀ i : I, C(KP i, ℝ) => x 0 i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply 0)
  have hlim : ∀ᵐ x ∂ρ, Tendsto (fun n => x (n + 1) i) atTop (𝓝 (x 0 i)) := by
    filter_upwards [hconv] with x hx
    exact hx i
  -- Transfer the rectangle tails to the coupling through the prescribed marginals.
  have htail' : ∀ᶠ n : ℕ in atTop, ∀ t, 0 < t →
      ρ {x | t < ‖x (n + 1) i‖} ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ ((3 : ℝ) / 4))) := by
    filter_upwards [htail] with n hn t ht
    have hs : MeasurableSet {f : ∀ i : I, C(KP i, ℝ) | t < ‖f i‖} :=
      measurableSet_lt measurable_const (measurable_pi_apply i).norm
    have heq : ρ {x | t < ‖x (n + 1) i‖} =
        μ {ω | t < ‖brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n ω i‖} := by
      have h1 : ρ {x | t < ‖x (n + 1) i‖} =
          (ρ.map (fun x => x (n + 1))) {f : ∀ i : I, C(KP i, ℝ) | t < ‖f i‖} := by
        rw [Measure.map_apply (measurable_pi_apply (n + 1)) hs]
        rfl
      rw [h1, hmarg n]
      change (μ.map (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n)) _ = _
      rw [Measure.map_apply_of_aemeasurable
        (aemeasurable_brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW n) hs]
      rfl
    rw [heq]
    exact hn t ht
  exact tendsto_exp_rpow_norm_sub_of_eventually_stretched_tail ρ
    (fun n x => x (n + 1) i) (fun x => x 0 i) hUm hVm hlim ((3 : ℝ) / 4) C c
    (by norm_num) hC hc htail'

end KPZIdentification.BLPPLandscape

end
