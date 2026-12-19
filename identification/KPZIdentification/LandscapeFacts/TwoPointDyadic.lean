module

public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
public import PathLaws.LastPassage.ContinuumDyadicLandscapeLawInterface
import KPZIdentification.LandscapeFacts.Presentation
import KPZIdentification.LandscapeFacts.AirySheetInputs
import PathLaws.LastPassage.ContinuumDyadicSkewIncrementTail
import PathLaws.LastPassage.HeadlineAiryGaussianIncrement
import PathLaws.LastPassage.HeadlineSheetSeamExcessWired
import PathLaws.LastPassage.AiryActualOnePointTail
import PathLaws.LastPassage.CHActualAiryPathLimit

/-! # Two-point tails of the directed landscape at dyadic times

Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Lemma 10.4, for a directed-landscape law `P` at
points whose times are dyadic. With `K(x, s; y, t) = L(x, s; y, t) + (x - y)²/(t - s)` the
stationary version, `u₁ = (x₁, t₁; y₁, s₁)`, `u₂ = (x₂, t₂; y₂, s₂)`, `(x̂₂, ŷ₂)` the points at
times `t₁, s₁` on the line through `(x₂, t₂)` and `(y₂, s₂)`, `χ = max(|x₁ - x̂₂|, |y₁ - ŷ₂|)` and
`τ = max(|t₁ - t₂|, |s₁ - s₂|)`:
`P[|K(u₁) - K(u₂)| > m τ^{1/3} + ℓ χ^{1/2}] ≤ C e^{-D m^{3/2}} + C e^{-D ℓ²}`.

The package proves this for its dyadic landscape law (`dyadicLandscape_skew_increment_tail`); we
transport it to `P` through the dyadic presentation `P = Pd.map G` (`exists_dyadicPresentation`).
The extension to real times is in `TwoPoint.lean`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- The threshold `m τ^{1/3} + ℓ χ^{1/2}` of DOV Lemma 10.4 for the points
`u₁ = (x₁, t₁; y₁, s₁)` and `u₂ = (x₂, t₂; y₂, s₂)`. -/
@[expose] noncomputable def landscapeTwoPointThreshold (m ℓ x₁ y₁ t₁ s₁ x₂ y₂ t₂ s₂ : ℝ) : ℝ :=
  let c := (y₂ - x₂) / (s₂ - t₂)
  let a := x₂ - c * t₂
  let xhat := a + c * t₁
  let yhat := a + c * s₁
  let τ := max |t₁ - t₂| |s₁ - s₂|
  let χ := max |x₁ - xhat| |y₁ - yhat|
  m * τ ^ ((1 : ℝ) / 3) + ℓ * Real.sqrt χ

/-- The stationary landscape value `L(x, t; y, s) + (x - y)²/(s - t)`. -/
@[expose] noncomputable def landscapeStationaryValue (g : C(DirectedLandscapeDomain, ℝ))
    (x y t s : ℝ) (h : t < s) : ℝ :=
  g (continuumMetricPoint x y t s h) + (x - y) ^ 2 / (s - t)

/-- The stationary value at a fixed point is measurable. -/
theorem measurable_landscapeStationaryValue (x y t s : ℝ) (h : t < s) :
    Measurable fun g : C(DirectedLandscapeDomain, ℝ) => landscapeStationaryValue g x y t s h :=
  (ContinuousMap.measurable_eval _).add measurable_const

private theorem dyadicPd_tail {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {L : ProbabilityMeasure LineEnsemble} {Pd : ProbabilityMeasure DyadicLandscape}
    (hL : Tendsto (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
      (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) atTop (𝓝 L))
    (hσ : IsAirySheet σ) (hσL : IsAirySheetLaw L σ) (hc : IsDyadicSheetCompositionLaw σ)
    (hPd : IsDyadicLandscapeLaw σ Pd) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (I J : DyadicInterval) (x₁ y₁ x₂ y₂ m ℓ : ℝ),
      0 < m → 0 < ℓ →
      Pd.toMeasure.real {f | landscapeTwoPointThreshold m ℓ x₁ y₁ I.1.1.1 I.1.2.1 x₂ y₂
        J.1.1.1 J.1.2.1 < |dyadicStationary f I (x₁, y₁) - dyadicStationary f J (x₂, y₂)|} ≤
        C * Real.exp (-D * m ^ ((3 : ℝ) / 2)) + C * Real.exp (-D * ℓ ^ 2) := by
  -- The unit one-point tail of the coupled sheet, as in `airySheet_actual_dyadic_edge_bounds`.
  obtain ⟨L', hL', _, hrect⟩ :=
    rescaledMelon_actual_ordered_padded_path_limit (fun n : ℕ =>
      (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) (fun _ => rfl)
  have hLL' : L = L' := tendsto_nhds_unique hL hL'
  subst L'
  obtain ⟨C₀, d₀, hC₀, hd₀, htail₀⟩ := airySheet_absolute_tail L hrect σ hσL
  have hunit : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ m : ℝ, 0 < m →
      σ.toMeasure.real {q | m < |q (0, 0)|} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
    refine ⟨2 * C₀, d₀, by positivity, hd₀, fun m hm => ?_⟩
    simpa using htail₀ 0 0 m hm
  exact dyadicLandscape_skew_increment_tail L σ hσL hc hσL.1 (isAirySheet_terminalShift hσ)
    (isAirySheet_reflection hσ) (airy_actual_gaussian_increment_tail L hL) hunit
    (airySheet_actual_seam_excess_tail L hL σ hσL) Pd hPd

/-- DOV Lemma 10.4 for a directed-landscape law at dyadic times. -/
theorem landscape_two_point_tail_dyadic {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (I J : DyadicInterval) (x₁ y₁ x₂ y₂ m ℓ : ℝ),
      0 < m → 0 < ℓ →
      P.toMeasure.real {g | landscapeTwoPointThreshold m ℓ x₁ y₁ I.1.1.1 I.1.2.1 x₂ y₂
        J.1.1.1 J.1.2.1 < |landscapeStationaryValue g x₁ y₁ I.1.1.1 I.1.2.1 I.2 -
          landscapeStationaryValue g x₂ y₂ J.1.1.1 J.1.2.1 J.2|} ≤
        C * Real.exp (-D * m ^ ((3 : ℝ) / 2)) + C * Real.exp (-D * ℓ ^ 2) := by
  obtain ⟨σ, L, Pd, G, hL, hσ, hσL, hc, _, hPd, hG, hAgree, rfl⟩ := exists_dyadicPresentation hP
  obtain ⟨C, D, hC, hD, hdy⟩ := dyadicPd_tail hL hσ hσL hc hPd
  refine ⟨C, D, hC, hD, fun I J x₁ y₁ x₂ y₂ m ℓ hm hℓ => ?_⟩
  set S : Set C(DirectedLandscapeDomain, ℝ) := {g | landscapeTwoPointThreshold m ℓ x₁ y₁
    I.1.1.1 I.1.2.1 x₂ y₂ J.1.1.1 J.1.2.1 < |landscapeStationaryValue g x₁ y₁ I.1.1.1 I.1.2.1 I.2 -
      landscapeStationaryValue g x₂ y₂ J.1.1.1 J.1.2.1 J.2|} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    ((measurable_landscapeStationaryValue _ _ _ _ _).sub
      (measurable_landscapeStationaryValue _ _ _ _ _)).abs
  -- On the agreement event the extension reads the dyadic slabs.
  have hae : (G ⁻¹' S : Set DyadicLandscape) =ᵐ[Pd.toMeasure]
      {f | landscapeTwoPointThreshold m ℓ x₁ y₁ I.1.1.1 I.1.2.1 x₂ y₂ J.1.1.1 J.1.2.1 <
        |dyadicStationary f I (x₁, y₁) - dyadicStationary f J (x₂, y₂)|} := by
    filter_upwards [hAgree] with f hf
    have h₁ : G f (continuumMetricPoint x₁ y₁ I.1.1.1 I.1.2.1 I.2) = f I (x₁, y₁) :=
      congrArg (fun F : C(ℝ × ℝ, ℝ) => F (x₁, y₁)) (hf I)
    have h₂ : G f (continuumMetricPoint x₂ y₂ J.1.1.1 J.1.2.1 J.2) = f J (x₂, y₂) :=
      congrArg (fun F : C(ℝ × ℝ, ℝ) => F (x₂, y₂)) (hf J)
    change (_ < |(G f (continuumMetricPoint x₁ y₁ I.1.1.1 I.1.2.1 I.2) + _) -
      (G f (continuumMetricPoint x₂ y₂ J.1.1.1 J.1.2.1 J.2) + _)|) = _
    rw [h₁, h₂]
    rfl
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hG hS,
    measure_congr hae, ← measureReal_def]
  exact hdy I J x₁ y₁ x₂ y₂ m ℓ hm hℓ

end KPZIdentification.LandscapeFacts

end
