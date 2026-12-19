module

public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import KPZIdentification.Frozen.Defs.DovToField
public import PathLaws.LastPassage.ContinuumLandscapeLawInterface
import KPZIdentification.Independence.PointwiseLimit
import KPZIdentification.Independence.TouchingSlices

/-!
# Touching independence in DOV coordinates (A-K4 node U1, clause 2 form)

Clause 2 of DOV's `IsContinuumLandscapeLaw` asks for independence of the fixed-time slices
`continuumLandscapeSlab (t i) (s i)` (start time `t i`, end time `s i`) whenever
`s i ≤ t j ∨ s j ≤ t i` for `i ≠ j`. For a law `μ` with `increment_independent μ` and any
measurable `F : Field → C(DirectedLandscapeDomain, ℝ)` that inverts the frozen coordinate
change (`dovToField (F K) = K`), the pushforward `μ.map F` satisfies this clause. A concrete
such `F` is `dovFromField` below.
-/

public section

namespace KPZIdentification.Independence

open MeasureTheory ProbabilityTheory Set KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft

/-- DOV's separation condition makes the open intervals pairwise disjoint. -/
theorem pairwise_disjoint_Ioo_of_dovSep {k : ℕ} {t s : Fin k → ℝ}
    (hsep : ∀ i j, i ≠ j → s i ≤ t j ∨ s j ≤ t i) :
    Pairwise fun i j => Disjoint (Ioo (t i) (s i)) (Ioo (t j) (s j)) := by
  intro i j hij
  rw [Ioo_disjoint_Ioo]
  rcases hsep i j hij with h | h
  · exact (min_le_left _ _).trans (h.trans (le_max_right _ _))
  · exact (min_le_right _ _).trans (h.trans (le_max_left _ _))

/-- DOV's fixed-time slice is a measurable function of the landscape. -/
theorem measurable_continuumLandscapeSlab (t s : ℝ) (hts : t < s) :
    Measurable (continuumLandscapeSlab t s hts) :=
  (ContinuousMap.continuous_precomp _).measurable

/-- A DOV slice of a landscape that inverts `dovToField` is the host's two-time slice. -/
theorem continuumLandscapeSlab_eq_slice {F : Field → C(DirectedLandscapeDomain, ℝ)}
    (hF : ∀ K, dovToField (F K) = K) (K : Field) {t s : ℝ} (hts : t < s) :
    continuumLandscapeSlab t s hts (F K) =
      K.comp ⟨fun (z : ℝ × ℝ) => ⟨(z.1, t, z.2, s), hts⟩, by fun_prop⟩ := by
  ext z
  conv_rhs => rw [← hF K]
  rfl

/-- **Touching independence, DOV form (clause 2 of `IsContinuumLandscapeLaw`).** -/
theorem iIndepFun_continuumLandscapeSlab_map {μ : FieldLaw} (hμ : increment_independent μ)
    {F : Field → C(DirectedLandscapeDomain, ℝ)} (hFm : Measurable F)
    (hF : ∀ K, dovToField (F K) = K) (k : ℕ) (t s : Fin k → ℝ) (hts : ∀ i, t i < s i)
    (hsep : ∀ i j, i ≠ j → s i ≤ t j ∨ s j ≤ t i) :
    iIndepFun (fun i g => continuumLandscapeSlab (t i) (s i) (hts i) g)
      (μ.map F).toMeasure := by
  rw [ProbabilityMeasure.toMeasure_map,
    indep_iIndepFun_map_iff hFm fun i => measurable_continuumLandscapeSlab _ _ (hts i)]
  simp_rw [continuumLandscapeSlab_eq_slice hF]
  exact iIndepFun_slice_of_disjoint_Ioo hμ k t s hts (pairwise_disjoint_Ioo_of_dovSep hsep)

/-- The DOV form of touching independence for a law satisfying `IsDLLaw`. -/
theorem isDLLaw_iIndepFun_continuumLandscapeSlab_map {μ : FieldLaw} (hμ : IsDLLaw μ)
    {F : Field → C(DirectedLandscapeDomain, ℝ)} (hFm : Measurable F)
    (hF : ∀ K, dovToField (F K) = K) (k : ℕ) (t s : Fin k → ℝ) (hts : ∀ i, t i < s i)
    (hsep : ∀ i j, i ≠ j → s i ≤ t j ∨ s j ≤ t i) :
    iIndepFun (fun i g => continuumLandscapeSlab (t i) (s i) (hts i) g)
      (μ.map F).toMeasure :=
  iIndepFun_continuumLandscapeSlab_map hμ.1 hFm hF k t s hts hsep

/-- The inverse coordinate change `![x, y, s, t] ↦ (x, s, y, t)`. -/
@[expose] def dovToR4upIndep : C(DirectedLandscapeDomain, R4up) where
  toFun u := ⟨(u.1 0, u.1 2, u.1 1, u.1 3), u.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h (i : Fin 4) : Continuous fun u : DirectedLandscapeDomain => u.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact (h 0).prodMk ((h 2).prodMk ((h 1).prodMk (h 3)))

/-- A field read in DOV coordinates; it inverts `dovToField`. -/
@[expose] def dovFromField : C(Field, C(DirectedLandscapeDomain, ℝ)) :=
  ContinuousMap.compRightContinuousMap ℝ dovToR4upIndep

theorem dovToField_dovFromField (K : Field) : dovToField (dovFromField K) = K :=
  ContinuousMap.ext fun _ => rfl

/-- Touching independence for the concrete pushforward `μ.map dovFromField`. -/
theorem isDLLaw_iIndepFun_continuumLandscapeSlab_dovFromField {μ : FieldLaw} (hμ : IsDLLaw μ)
    (k : ℕ) (t s : Fin k → ℝ) (hts : ∀ i, t i < s i)
    (hsep : ∀ i j, i ≠ j → s i ≤ t j ∨ s j ≤ t i) :
    iIndepFun (fun i g => continuumLandscapeSlab (t i) (s i) (hts i) g)
      (μ.map dovFromField).toMeasure :=
  isDLLaw_iIndepFun_continuumLandscapeSlab_map hμ dovFromField.continuous.measurable
    dovToField_dovFromField k t s hts hsep

end KPZIdentification.Independence

end
