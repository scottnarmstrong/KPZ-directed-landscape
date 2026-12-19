module

public import KPZIdentification.LandscapeFacts.Transfer
import KPZIdentification.LandscapeFacts.AirySheetInputs
import PathLaws.LastPassage.ContinuumDyadicStationarySymmetries

/-! # Flip symmetry of the directed landscape

Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Lemma 10.2 (3):
`L(x, t; y, t + s) =d L(-y, -s - t; -x, -t)`; equivalently (Dauvergne–Zhang arXiv:2412.13032v3,
Lemma 2.6 (3), second equality) `L(x, s; y, t) =d L(-y, -t; -x, -s)`, for every law `P` with
`IsDirectedLandscapeLaw P`, as continuous functions on `DirectedLandscapeDomain`. -/

public section

open MeasureTheory ProbabilityTheory

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- The space-time flip of the landscape domain, `(x, s; y, t) ↦ (-y, -t; -x, -s)`. -/
@[expose] def landscapeDomainFlip : C(DirectedLandscapeDomain, DirectedLandscapeDomain) where
  toFun u := ⟨![-u.1 1, -u.1 0, -u.1 3, -u.1 2], by simpa using u.2⟩
  continuous_toFun := by
    have hc (j : Fin 4) : Continuous fun u : DirectedLandscapeDomain => u.1 j :=
      (continuous_apply j).comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;> exact (hc _).neg

/-- The flipped field `L(-y, -t; -x, -s)`. -/
@[expose] def landscapeFlip (g : C(DirectedLandscapeDomain, ℝ)) : C(DirectedLandscapeDomain, ℝ) :=
  g.comp landscapeDomainFlip

/-- The flip read at a point. -/
@[simp] theorem landscapeFlip_apply (g : C(DirectedLandscapeDomain, ℝ)) (x y s t : ℝ)
    (h : s < t) :
    landscapeFlip g (continuumMetricPoint x y s t h) =
      g (continuumMetricPoint (-y) (-x) (-t) (-s) (neg_lt_neg h)) :=
  rfl

/-- The flip is an involution. -/
theorem landscapeFlip_landscapeFlip (g : C(DirectedLandscapeDomain, ℝ)) :
    landscapeFlip (landscapeFlip g) = g :=
  landscape_ext_metricPoint fun x y s t hst => by simp

/-- The flip is continuous on the field space. -/
theorem continuous_landscapeFlip : Continuous landscapeFlip :=
  ContinuousMap.continuous_precomp _

/-- The flip is a measurable embedding. -/
theorem measurableEmbedding_landscapeFlip : MeasurableEmbedding landscapeFlip :=
  landscape_measurableEmbedding_of_inverse continuous_landscapeFlip continuous_landscapeFlip
    landscapeFlip_landscapeFlip landscapeFlip_landscapeFlip

/-- DOV Lemma 10.2 (3), flip symmetry: `L(x, s; y, t) =d L(-y, -t; -x, -s)` as continuous
functions on `DirectedLandscapeDomain`. -/
theorem map_landscapeFlip {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) : P.map landscapeFlip = P := by
  refine map_eq_of_transfer hP _ measurableEmbedding_landscapeFlip
    (fun i => ⟨(-i.1.2, -i.1.1), neg_lt_neg i.2⟩) (fun _ => airySheetReflection)
    (fun _ => continuous_airySheetReflection.measurable) (fun g i => rfl) ?_ ?_ ?_
  · -- Reversing time preserves durations; reflection preserves the scaled sheet law.
    intro σ hσ i
    rw [landscapeSheet_reflection_scaled_law σ (isAirySheet_reflection hσ)]
    exact congrArg σ.toMeasure.map (continuumLandscapeScaleSheet_congr _ _ (by ring))
  · -- Reversing time exchanges the two separation orders.
    intro i j hij
    exact hij.elim (fun h => Or.inr (neg_le_neg h)) (fun h => Or.inl (neg_le_neg h))
  · -- Reverse the order of the two pieces and negate the seam.
    intro g hg x y t r s htr hrs
    obtain ⟨hle, w, hw⟩ := hg (-y) (-x) (-s) (-r) (-t) (neg_lt_neg hrs) (neg_lt_neg htr)
    refine ⟨fun z => ?_, -w, ?_⟩
    · have h := hle (-z)
      simp only [landscapeFlip_apply]
      linarith
    · simp only [landscapeFlip_apply, neg_neg]
      linarith

end KPZIdentification.LandscapeFacts

end
