module

public import KPZIdentification.BLPPLandscape.Readout
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import KPZIdentification.BLPPLandscape.LimitLaw
import KPZIdentification.BLPPLandscape.SubseqLimit
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # Brownian LPP converges to the directed landscape (DOV Theorem 11.1, in law)

**Main result.** `blppLandscape_tendstoInDistribution`: for independent two-sided Brownian
motions `W j`, `j ∈ ℤ`, and any finitely many points `z_1, …, z_m` of `R⁴↑` (DOV's
coordinates `![x, y, t, s]`), the vector of rescaled last passage values
`L_n(z_j) = n^{1/6}(B[(x, t)_n → (y, s)_n] - 2(s - t)√n - 2(y - x)n^{1/6})` (DOV (112))
converges in distribution, along the full sequence `n → ∞`, to `(L(z_j))_j` where `L` has
the directed landscape law.

Proof: the package's tightness gives, inside every subsequence, a further subsequence with
a finite-dimensional limit `Q` (`brownian_continuum_finite_distributions_subseq_of_subseq`);
every such `Q` is the directed landscape (`blpp_limit_eq_directedLandscape`); so the full
sequence converges. -/

public section

open MeasureTheory ProbabilityTheory Filter PathLaws PathLaws.DL PathLaws.DL.Draft
open scoped Topology

namespace KPZIdentification.BLPPLandscape

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- The padded readouts converge in finite-dimensional distributions to the directed
landscape along the full sequence, on the completed Brownian source. -/
theorem brownianFiniteContinuumEvaluation_tendsto_directedLandscape {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P)
    {m : ℕ} (z : Fin m → DirectedLandscapeDomain) :
    TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z n ω)
      atTop (fun g : C(DirectedLandscapeDomain, ℝ) => fun j => g (z j))
      (fun _ => μ.completion) P.toMeasure := by
  refine ⟨fun n => (measurable_brownianFiniteContinuumEvaluation μ W hW z n).aemeasurable,
    (Measurable.of_eval fun j => ContinuousMap.measurable_eval (z j)).aemeasurable, ?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ψ, hψ, hnsψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨Q, φ, hφ, hlim⟩ :=
    brownian_continuum_finite_distributions_subseq_of_subseq μ W hW hind (ns ∘ ψ) hnsψ
  have hQ : Q = P := blpp_limit_eq_directedLandscape μ W hW hind P hP Q
    (fun n => (ns ∘ ψ) (φ n)) (hnsψ.comp hφ) hlim
  subst hQ
  exact ⟨ψ ∘ φ, (hlim m z).tendsto⟩

/-- **DOV Theorem 11.1 (convergence in law of finite-dimensional distributions).** For
independent two-sided Brownian motions `W j`, the DOV readouts `L_n(z_j)` of (112) at
finitely many points `z_j ∈ R⁴↑` converge jointly in distribution to `(L(z_j))_j`, where
`L` has the directed landscape law `P`. -/
theorem blppLandscape_tendstoInDistribution {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P)
    {m : ℕ} (z : Fin m → DirectedLandscapeDomain) :
    TendstoInDistribution (fun n ω j => blppLandscapeReadout W n (z j) ω) atTop
      (fun g : C(DirectedLandscapeDomain, ℝ) => fun j => g (z j))
      (fun _ => μ) P.toMeasure := by
  have h := brownianFiniteContinuumEvaluation_tendsto_directedLandscape μ W hW hind P hP z
  have hF := aemeasurable_blppLandscapeReadout_vector μ W hW z
  refine ⟨hF, h.aemeasurable_limit, ?_⟩
  apply h.tendsto.congr'
  filter_upwards [brownianFiniteContinuumEvaluation_eventually_eq W z] with n hn
  apply Subtype.ext
  let G : Ω → Fin m → ℝ := fun ω j => blppLandscapeReadout W n (z j) ω
  have hFc : @Measurable (NullMeasurableSpace Ω μ) (Fin m → ℝ) _ _ G := (hF n).nullMeasurable
  have hmap : μ.completion.map (fun ω : NullMeasurableSpace Ω μ => G ω) = μ.map G := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hFc hA, Measure.map_apply_of_aemeasurable (hF n) hA]
    rfl
  have he : (fun ω : NullMeasurableSpace Ω μ => brownianFiniteContinuumEvaluation W z n ω) =
      fun ω : NullMeasurableSpace Ω μ => G ω := funext hn
  change μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
    brownianFiniteContinuumEvaluation W z n ω) = μ.map G
  rw [he, hmap]

end KPZIdentification.BLPPLandscape

end
