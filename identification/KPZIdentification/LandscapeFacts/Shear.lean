module

public import KPZIdentification.LandscapeFacts.Transfer
import KPZIdentification.LandscapeFacts.AirySheetInputs
import PathLaws.LastPassage.ContinuumDyadicStationarySymmetries

/-! # Skew stationarity of the directed landscape

Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Lemma 10.2 (4): for every real `c`,
`L(x, t; y, t + s) =d L(x + ct, t; y + ct + sc, t + s) + s⁻¹[(x - y - sc)² - (x - y)²]`, for every
law `P` with `IsDirectedLandscapeLaw P`, as continuous functions on `DirectedLandscapeDomain`.

The correction `s⁻¹[(x - y - sc)² - (x - y)²]` equals `2c(y - x) + c²s`
(`landscapeShear_apply_dov`). Dauvergne–Zhang (arXiv:2412.13032v3) Lemma 2.6 (4) prints the
correction with the opposite sign; the one-point law `L(x, 0; y, 1) =d TW - (x - y)²` shows that
DOV's sign is the correct one, and that is the form proved here. -/

public section

open MeasureTheory ProbabilityTheory

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- The shear of the landscape domain, `(x, s; y, t) ↦ (x + cs, s; y + ct, t)`. -/
@[expose] def landscapeDomainShear (c : ℝ) :
    C(DirectedLandscapeDomain, DirectedLandscapeDomain) where
  toFun u := ⟨![u.1 0 + c * u.1 2, u.1 1 + c * u.1 3, u.1 2, u.1 3], by simpa using u.2⟩
  continuous_toFun := by
    have hc (j : Fin 4) : Continuous fun u : DirectedLandscapeDomain => u.1 j :=
      (continuous_apply j).comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;>
      first | exact hc _ | exact (hc _).add (continuous_const.mul (hc _))

/-- The shear correction `2c(y - x) + c²(t - s)` as a continuous function on the domain. -/
@[expose] def landscapeShearCorrection (c : ℝ) : C(DirectedLandscapeDomain, ℝ) where
  toFun u := 2 * c * (u.1 1 - u.1 0) + c ^ 2 * (u.1 3 - u.1 2)
  continuous_toFun := by
    have hc (j : Fin 4) : Continuous fun u : DirectedLandscapeDomain => u.1 j :=
      (continuous_apply j).comp continuous_subtype_val
    exact (continuous_const.mul ((hc 1).sub (hc 0))).add
      (continuous_const.mul ((hc 3).sub (hc 2)))

/-- The sheared field `L(x + cs, s; y + ct, t) + 2c(y - x) + c²(t - s)`. -/
@[expose] def landscapeShear (c : ℝ) (g : C(DirectedLandscapeDomain, ℝ)) :
    C(DirectedLandscapeDomain, ℝ) :=
  g.comp (landscapeDomainShear c) + landscapeShearCorrection c

/-- The shear read at a point. -/
@[simp] theorem landscapeShear_apply (c : ℝ) (g : C(DirectedLandscapeDomain, ℝ))
    (x y s t : ℝ) (h : s < t) :
    landscapeShear c g (continuumMetricPoint x y s t h) =
      g (continuumMetricPoint (x + c * s) (y + c * t) s t h) +
        (2 * c * (y - x) + c ^ 2 * (t - s)) :=
  rfl

/-- The sheared field in the form of DOV Lemma 10.2 (4). -/
theorem landscapeShear_apply_dov (c : ℝ) (g : C(DirectedLandscapeDomain, ℝ))
    (x y s t : ℝ) (h : s < t) :
    landscapeShear c g (continuumMetricPoint x y s t h) =
      g (continuumMetricPoint (x + c * s) (y + c * t) s t h) +
        ((x - y - (t - s) * c) ^ 2 - (x - y) ^ 2) / (t - s) := by
  rw [landscapeShear_apply, dyadic_shear_correction c s t x y h]

/-- The shear by `-c` undoes the shear by `c`. -/
theorem landscapeShear_neg_landscapeShear (c : ℝ) (g : C(DirectedLandscapeDomain, ℝ)) :
    landscapeShear (-c) (landscapeShear c g) = g := by
  apply landscape_ext_metricPoint
  intro x y s t hst
  simp only [landscapeShear_apply]
  have hp : continuumMetricPoint (x + -c * s + c * s) (y + -c * t + c * t) s t hst =
      continuumMetricPoint x y s t hst := by
    congr 1 <;> ring
  rw [hp]
  ring

/-- The shear is continuous on the field space. -/
theorem continuous_landscapeShear (c : ℝ) : Continuous (landscapeShear c) :=
  (ContinuousMap.continuous_precomp _).add continuous_const

/-- The shear is a measurable embedding. -/
theorem measurableEmbedding_landscapeShear (c : ℝ) :
    MeasurableEmbedding (landscapeShear c) :=
  landscape_measurableEmbedding_of_inverse (continuous_landscapeShear c)
    (continuous_landscapeShear (-c)) (landscapeShear_neg_landscapeShear c)
    (fun g => by simpa only [neg_neg] using landscapeShear_neg_landscapeShear (-c) g)

private theorem landscapeShear_slab (c : ℝ) (g : C(DirectedLandscapeDomain, ℝ))
    (i : {p : ℝ × ℝ // p.1 < p.2}) :
    continuumLandscapeSlab i.1.1 i.1.2 i.2 (landscapeShear c g) =
      landscapeSheetShift (i.1.2 - i.1.1) (sub_pos.mpr i.2) (c * i.1.1) (c * i.1.2)
        (continuumLandscapeSlab i.1.1 i.1.2 i.2 g) := by
  ext p
  have hd : i.1.2 - i.1.1 ≠ 0 := ne_of_gt (sub_pos.mpr i.2)
  have hδ : c * i.1.2 - c * i.1.1 = c * (i.1.2 - i.1.1) := by ring
  change landscapeShear c g (continuumMetricPoint p.1 p.2 i.1.1 i.1.2 i.2) =
    g (continuumMetricPoint (p.1 + c * i.1.1) (p.2 + c * i.1.2) i.1.1 i.1.2 i.2) +
      (2 * (p.2 - p.1) * (c * i.1.2 - c * i.1.1) + (c * i.1.2 - c * i.1.1) ^ 2) /
        (i.1.2 - i.1.1)
  rw [landscapeShear_apply, hδ]
  field_simp

/-- DOV Lemma 10.2 (4), skew stationarity with a real parameter `c`:
`L(x, s; y, t) =d L(x + cs, s; y + ct, t) + 2c(y - x) + c²(t - s)` as continuous functions on
`DirectedLandscapeDomain` (see `landscapeShear_apply_dov` for DOV's form of the correction). -/
theorem map_landscapeShear {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (c : ℝ) : P.map (landscapeShear c) = P := by
  refine map_eq_of_transfer hP _ (measurableEmbedding_landscapeShear c) id
    (fun i => landscapeSheetShift (i.1.2 - i.1.1) (sub_pos.mpr i.2) (c * i.1.1) (c * i.1.2))
    (fun _ => (ContinuousMap.measurable_iff_eval.mpr fun _ =>
      (ContinuousMap.measurable_eval _).add measurable_const))
    (landscapeShear_slab c) ?_ (fun _ _ h => h) ?_
  · intro σ hσ i
    exact landscapeSheetShift_scaled_law σ (isAirySheet_diagonalShift hσ)
      (isAirySheet_terminalShift hσ) _ _ _ _
  · -- Shift the seam by `c r`; the corrections add across the seam.
    intro g hg x y t r s htr hrs
    obtain ⟨hle, z, hz⟩ := hg (x + c * t) (y + c * s) t r s htr hrs
    refine ⟨fun w => ?_, z - c * r, ?_⟩
    · have hw := hle (w + c * r)
      have hcor := dyadic_shear_correction_add c t r s x w y
      simp only [landscapeShear_apply]
      linarith
    · have hcor := dyadic_shear_correction_add c t r s x (z - c * r) y
      simp only [landscapeShear_apply, sub_add_cancel]
      linarith

end KPZIdentification.LandscapeFacts

end
