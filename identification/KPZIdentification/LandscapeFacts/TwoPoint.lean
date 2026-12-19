module

public import KPZIdentification.LandscapeFacts.TwoPointDyadic
import PathLaws.LastPassage.ContinuumDyadicRealSlabLaws

/-! # Two-point tails of the directed landscape

Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Lemma 10.4, for every law `P` with
`IsDirectedLandscapeLaw P` and all real points. With `K = L + (x - y)²/(t - s)` the stationary
version, `u₁ = (x₁, t₁; y₁, s₁)`, `u₂ = (x₂, t₂; y₂, s₂)`, `x̂₂ = a + c t₁`, `ŷ₂ = a + c s₁` the
points at times `t₁, s₁` on the line through `(x₂, t₂)` and `(y₂, s₂)` (slope `c`),
`χ = max(|x₁ - x̂₂|, |y₁ - ŷ₂|)` and `τ = max(|t₁ - t₂|, |s₁ - s₂|)`:
`P[|K(u₁) - K(u₂)| > m τ^{1/3} + ℓ χ^{1/2}] ≤ C e^{-D m^{3/2}} + C e^{-D ℓ²}`.

DOV state the lemma with Euclidean norms for `χ, τ`, and Dauvergne–Zhang (arXiv:2412.13032v3,
Lemma 3.4) with sums; both dominate the maxima used here, so their events are contained in ours.

Proof: the dyadic case (`landscape_two_point_tail_dyadic`) and approximation of real times by
dyadic floors; the event is open in the times for each continuous field, so the bound passes to the
limit. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- If every point of `E` lies eventually in `F n`, the measure of `E` is at most a uniform
bound on the measures of the `F n`. -/
theorem measureReal_le_of_eventually_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E : Set Ω} {F : ℕ → Set Ω} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ n, μ.real (F n) ≤ B) (hE : ∀ ω ∈ E, ∀ᶠ n in atTop, ω ∈ F n) : μ.real E ≤ B := by
  have hsub : E ⊆ ⋃ N, ⋂ n, ⋂ (_ : N ≤ n), F n := by
    intro ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hE ω hω)
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr hN⟩
  have hmono : Monotone fun N => ⋂ n, ⋂ (_ : N ≤ n), F n := by
    intro a b hab ω hω
    simp only [Set.mem_iInter] at hω ⊢
    exact fun n hn => hω n (hab.trans hn)
  have hle : μ (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), F n) ≤ ENNReal.ofReal B := by
    rw [hmono.measure_iUnion]
    refine iSup_le fun N => ?_
    calc μ (⋂ n, ⋂ (_ : N ≤ n), F n) ≤ μ (F N) := measure_mono (Set.iInter₂_subset N le_rfl)
      _ = ENNReal.ofReal (μ.real (F N)) := (ofReal_measureReal (measure_ne_top μ _)).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hF N)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hB ((measure_mono hsub).trans hle)

/-- The dyadic floor `⌊2ᵏ t⌋ / 2ᵏ` as a dyadic clock. -/
private noncomputable def floorClock (k : ℕ) (t : ℝ) : DyadicClock :=
  ⟨(⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k, ⟨k, dyadicClock_floor_mem k t⟩⟩

private theorem tendsto_floorClock (K : ℕ) (t : ℝ) :
    Tendsto (fun n => (floorClock (n + K) t).1) atTop (𝓝 t) :=
  (tendsto_dyadicClock_floor t).comp (tendsto_add_atTop_nat K)

private theorem tendsto_continuumMetricPoint {x y s t : ℝ} {a b : ℕ → ℝ}
    (hab : ∀ n, a n < b n) (hst : s < t) (ha : Tendsto a atTop (𝓝 s))
    (hb : Tendsto b atTop (𝓝 t)) :
    Tendsto (fun n => continuumMetricPoint x y (a n) (b n) (hab n)) atTop
      (𝓝 (continuumMetricPoint x y s t hst)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact ha
  · exact hb

private theorem tendsto_landscapeStationaryValue (g : C(DirectedLandscapeDomain, ℝ))
    {x y s t : ℝ} {a b : ℕ → ℝ} (hab : ∀ n, a n < b n) (hst : s < t)
    (ha : Tendsto a atTop (𝓝 s)) (hb : Tendsto b atTop (𝓝 t)) :
    Tendsto (fun n => landscapeStationaryValue g x y (a n) (b n) (hab n)) atTop
      (𝓝 (landscapeStationaryValue g x y s t hst)) :=
  ((g.continuous.tendsto _).comp (tendsto_continuumMetricPoint hab hst ha hb)).add
    (tendsto_const_nhds.div (hb.sub ha) (sub_ne_zero.mpr hst.ne'))

private theorem tendsto_landscapeTwoPointThreshold (m ℓ x₁ y₁ x₂ y₂ : ℝ)
    {t₁ s₁ t₂ s₂ : ℝ} (h₂ : t₂ < s₂) {a₁ b₁ a₂ b₂ : ℕ → ℝ}
    (ha₁ : Tendsto a₁ atTop (𝓝 t₁)) (hb₁ : Tendsto b₁ atTop (𝓝 s₁))
    (ha₂ : Tendsto a₂ atTop (𝓝 t₂)) (hb₂ : Tendsto b₂ atTop (𝓝 s₂)) :
    Tendsto (fun n => landscapeTwoPointThreshold m ℓ x₁ y₁ (a₁ n) (b₁ n) x₂ y₂ (a₂ n) (b₂ n))
      atTop (𝓝 (landscapeTwoPointThreshold m ℓ x₁ y₁ t₁ s₁ x₂ y₂ t₂ s₂)) := by
  have hc : Tendsto (fun n => (y₂ - x₂) / (b₂ n - a₂ n)) atTop
      (𝓝 ((y₂ - x₂) / (s₂ - t₂))) :=
    tendsto_const_nhds.div (hb₂.sub ha₂) (sub_ne_zero.mpr h₂.ne')
  have ha : Tendsto (fun n => x₂ - (y₂ - x₂) / (b₂ n - a₂ n) * a₂ n) atTop
      (𝓝 (x₂ - (y₂ - x₂) / (s₂ - t₂) * t₂)) :=
    tendsto_const_nhds.sub (hc.mul ha₂)
  have hτ := (((ha₁.sub ha₂).abs.max (hb₁.sub hb₂).abs).rpow_const
    (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3)))
  have hx₁ : Tendsto (fun _ : ℕ => x₁) atTop (𝓝 x₁) := tendsto_const_nhds
  have hy₁ : Tendsto (fun _ : ℕ => y₁) atTop (𝓝 y₁) := tendsto_const_nhds
  have hχ := ((hx₁.sub (ha.add (hc.mul ha₁))).abs.max
    (hy₁.sub (ha.add (hc.mul hb₁))).abs).sqrt
  exact (tendsto_const_nhds.mul hτ).add (tendsto_const_nhds.mul hχ)

/-- DOV Lemma 10.4, two-point tails of any directed-landscape law at all real points. -/
theorem landscape_two_point_tail {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (x₁ y₁ t₁ s₁ x₂ y₂ t₂ s₂ : ℝ) (h₁ : t₁ < s₁) (h₂ : t₂ < s₂)
      (m ℓ : ℝ), 0 < m → 0 < ℓ →
      let c := (y₂ - x₂) / (s₂ - t₂)
      let a := x₂ - c * t₂
      let xhat := a + c * t₁
      let yhat := a + c * s₁
      let τ := max |t₁ - t₂| |s₁ - s₂|
      let χ := max |x₁ - xhat| |y₁ - yhat|
      P.toMeasure.real {g | m * τ ^ ((1 : ℝ) / 3) + ℓ * Real.sqrt χ <
        |(g (continuumMetricPoint x₁ y₁ t₁ s₁ h₁) + (x₁ - y₁) ^ 2 / (s₁ - t₁)) -
          (g (continuumMetricPoint x₂ y₂ t₂ s₂ h₂) + (x₂ - y₂) ^ 2 / (s₂ - t₂))|} ≤
        C * Real.exp (-D * m ^ ((3 : ℝ) / 2)) + C * Real.exp (-D * ℓ ^ 2) := by
  obtain ⟨C, D, hC, hD, hdy⟩ := landscape_two_point_tail_dyadic hP
  refine ⟨C, D, hC, hD, fun x₁ y₁ t₁ s₁ x₂ y₂ t₂ s₂ h₁ h₂ m ℓ hm hℓ => ?_⟩
  -- Choose a resolution from which all dyadic floors keep both intervals strict.
  have hev : ∀ᶠ k in atTop, (floorClock k t₁).1 < (floorClock k s₁).1 ∧
      (floorClock k t₂).1 < (floorClock k s₂).1 :=
    ((tendsto_dyadicClock_floor t₁).eventually_lt (tendsto_dyadicClock_floor s₁) h₁).and
      ((tendsto_dyadicClock_floor t₂).eventually_lt (tendsto_dyadicClock_floor s₂) h₂)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  let I : ℕ → DyadicInterval := fun n =>
    ⟨(floorClock (n + K) t₁, floorClock (n + K) s₁), (hK (n + K) (Nat.le_add_left K n)).1⟩
  let J : ℕ → DyadicInterval := fun n =>
    ⟨(floorClock (n + K) t₂, floorClock (n + K) s₂), (hK (n + K) (Nat.le_add_left K n)).2⟩
  refine measureReal_le_of_eventually_mem P.toMeasure (by positivity)
    (fun n => hdy (I n) (J n) x₁ y₁ x₂ y₂ m ℓ hm hℓ) ?_
  -- For a fixed field, threshold and increment both converge along the dyadic floors.
  intro g hg
  have hthr := tendsto_landscapeTwoPointThreshold m ℓ x₁ y₁ x₂ y₂ h₂
    (tendsto_floorClock K t₁) (tendsto_floorClock K s₁)
    (tendsto_floorClock K t₂) (tendsto_floorClock K s₂)
  have hval₁ := tendsto_landscapeStationaryValue g (x := x₁) (y := y₁)
    (fun n => (I n).2) h₁ (tendsto_floorClock K t₁) (tendsto_floorClock K s₁)
  have hval₂ := tendsto_landscapeStationaryValue g (x := x₂) (y := y₂)
    (fun n => (J n).2) h₂ (tendsto_floorClock K t₂) (tendsto_floorClock K s₂)
  exact hthr.eventually_lt (hval₁.sub hval₂).abs hg

end KPZIdentification.LandscapeFacts

end
