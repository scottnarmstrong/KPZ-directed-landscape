# PK4 memo — RBM finite-N formula: route choice, M2a/M2b/M2 statements, M2c/M2d proved

Packet PK4 (A-K4, Route A of GRAPH.md §4a). Owned Lean directory:
`identification/KPZIdentification/RBM/Formula/` (10 files, 1287 lines, all built, zero warnings,
axioms = propext/Classical.choice/Quot.sound). Source: Nica–Quastel–Remenik arXiv:2002.02922v3
(`scope-dz/dl2/nqr.txt`), §§2, 5.

## 0. Summary

* **Proved in Lean (M2c, M2d):** NQR Prop. 5.6 (biorthogonality, degree, and uniqueness of the
  `Φ^n_k`) and NQR Prop. 5.7 (Exp(1)-walk hitting representation of `G_{0,n}`), plus the integral
  recursion (5.6) for `h^n_k`. Statements in §4.
* **Source defects found (must be carried by M2/M2d):**
  1. (5.10) is false as printed at `x₁ = X₀(1)` (NQR say "for any x₁, x₂"): NQR's `τ` uses the
     non-strict `B_k ≥ X₀(k+1)` while `∂^{−1}(x₁, X₀(1)) = 1_{x₁ > X₀(1)}`. For `n = 1`,
     `G_{0,1}(X₀(1), x₂) = 0` but the right side is `1`. Lean: `rbmG_ne_integral_hitting_at_barrier`.
     The proved statement assumes `x₁ ≠ X₀(1)`; that is all Thm 2.1 uses (`x₁ = η` is integrated
     against `ψ_{n_i}(t, η − z_i) dη`). Prop. 5.7 also needs ordered data
     (`X₀(1) ≥ X₀(2) ≥ ⋯ ≥ X₀(n)`, used in NQR's last step "`B_τ − x₂ > X₀(n−τ) − X₀(n) ≥ 0`");
     ties are allowed.
  2. (5.8) has a typo: it must read `K = −∂^{−(n_j−n_i)} 1_{n_i<n_j} + ∂^{n_i} e^{t∂²/2} G_{0,n_j} e^{−t∂²/2}`
     (not `∂^{n_i − n_j}`). With `G_{0,n} = ∑_{k} ∂^{−(n−k)} δ_{X₀(n−k)} ⊗ h^n_k(0,·)` and
     `Ψ^{n_i}_{n_i−k} = ∂^{n_i−k} e^{t∂²/2} δ_{X₀(k)}` only `∂^{n_i}` matches, and the final display of §5
     (`ψ_{n_i}(t, η − x_i)` = `∂^{n_i} e^{t∂²/2}(x_i, η)`) and (2.3)–(2.4) also use `∂^{n_i}`.
  3. Thm 5.1 is not proved in NQR (cited [War07 Prop 8], [FSW15 Prop 4.2], [WFS17 Lem 3.5], or
     "low-density limit of TASEP [Sas05; Bor+07]"); the §5.3 limits are explicitly not proved
     ("The limits can be proved rigorously but since we don't need it…").
  4. Prop. 5.6 holds for all `k, ℓ` (not only `< n`); biorthogonality alone does not determine
     `Φ^n_k` — the uniqueness needs the degree bound (2), proved here.
* **Recommendation for M2a/M2b: Route T (low-density limit of the host's TASEP formula)**, §2.

## 1. What the downstream needs

M2 (= NQR Thm 2.1, hitting form) feeds M2e (multi-narrow-wedge specialization) and M3 (1:2:3
limit to `K^FP`). M3 needs the Fredholm-series form with the hitting kernel; M2e needs only that
the walk's hit law is explicit for block data. So the target object is the Fredholm determinant on
`L²({n₁,…,n_m} × ℝ)` restricted to `z ≤ a`, in host vocabulary `KPZDirectedLandscape.Fredholm`
(`IsAdmissible`, `Kernel`, `detOneSub`), exactly as the host states BFPS/MQR for TASEP
(`KPZDirectedLandscape.TASEP.bfps_gap`: `∃ h : IsAdmissible (gapMeasure a) K, (law t y).real {…} = detOneSub ⟨K, h⟩`).

## 2. Route comparison for the finite-N formula (M2a + M2b)

| Route | What must be built | Reuse | New Lean (est.) | Risk |
| --- | --- | --- | --- | --- |
| **W. Warren PDE / Itô (FSW15 Prop 4.2)** | (a) Skorokhod structure `X(k) = B(k) − L(k)`, `L` increasing only on `{X(k) = X(k−1)}` (from (1.1)); (b) Itô formula for BM + continuous BV perturbation; (c) Schütz-type density `det[𝔉_{i−j}(y_{rev i} − x_{rev j})]`: smoothness, backward equation, Neumann-type boundary condition on the faces, growth bounds, `t ↓ 0` delta limit on the closed chamber; (d) martingale/optional-stopping uniqueness ⇒ M2a′; then (e) continuum Eynard–Mehta (M2b): signed GT-pattern measure via interlacing integrals, EM theorem, biorthogonalization, admissibility | DOV `PathLaws.Frozen.BI.P16Ito` (C¹² functions of Brownian vectors only), Feynman–Kac, product strong Markov; Prop 5.6 (this packet) | M2a′ 10–18k; M2b 6–10k (the host's discrete EM chain Antisym+Minors+Basis+Encode+Schur+Initial is ~4k lines; the continuum version adds Fubini/integrability everywhere) | high: (b) is a new stochastic-calculus layer; (c) boundary/initial analysis of a signed determinant |
| **L. Interlacing/LGV on Brownian melons** | Warren's GT-pattern process for *general* initial data (levels reflected off the level below), its intertwining with Dyson BM, then KM/LGV on the pattern; then the same continuum EM as W | DOV Karlin–McGregor `brownian_chamber_killed_transition`, Pitman/melon (`brownianMelonLaw`, `PitmanCanonical*`), Hermite/GUE kernels | 18–35k | very high: the package's melon/KM tools are for the *packed* start (LPP from a single row); the RBM event for general data needs LPP from every start row `ℓ` jointly, which is not a functional of one melon. No literature proof of Thm 5.1 along this line is in our sources. |
| **T. Low-density limit of the host TASEP formula** (NQR (1.2), "or it can alternately be derived by taking the low density limit of the result for TASEP") | (T1) TASEP from independent per-particle rate-1 Poisson clocks, equal in law to host `TASEP.law`; (T2) the min-plus variational formula `x_t(n) = min_ℓ [y(ℓ) − (n−ℓ) + min_paths Σ Poisson increments]`; (T3) invariance principle for `N` scaled compensated Poisson processes on `[0, t]` + 1-Lipschitz continuity of the LPP map in sup norm ⇒ M2a(T); (T4) passage from continuity points to all `a` (squeeze with the continuous limit determinant); (T5) kernel limit of host `biorthogonalKernel` (`qPower → ∂^{−m}`, `psiMode → Ψ` by local CLT for Poisson with derivatives, `phiMode → Φ` via `boundaryPolynomial → h` ((5.5)) and `newtonPoisson(−t) → e^{−t∂²/2}`), uniform Hadamard bounds, dominated convergence of the Fredholm series ⇒ M2b(T) | host `bfps_gap` (Schütz, EM, biorthogonalization — all discrete, done), host Fredholm-series API, host `WalkClt`/`WalkMax` (fourth moments, maximal inequalities), DOV `KolmogorovChentsov`, `SimpleWalkBridgeTightness` (template); Prop 5.6/5.7 (this packet) | T1 2–4k, T2 0.8–1.5k, T3 3–6k, T4 0.5–1k, T5 5–9k: **11–21k** | moderate: all steps are standard analysis/probability; no new stochastic calculus. Main technical point is the uniform bound in T5 (see §2.1). |

**Recommendation: Route T.** It is the only route that reuses the host's finished TASEP chain
(Schütz via the master equation, Eynard–Mehta, biorthogonalization; ~15k host lines) and needs
no continuum Eynard–Mehta and no Itô calculus for reflected processes. It is NQR's own third
suggested derivation. It also keeps A-K4 on one LPP model (BLPP, M5) — the TASEP model enters only
through its *finite-N* formula, not through any exponential-LPP → DL limit (so this is not GRAPH
Route B). Total for M2 (M2a + M2b + the M2d assembly of §3.3): **~13–25k**, versus 16–28k (W) and
24–45k (L).

### 2.1 Admissibility / uniform bounds (needed by M2b in every route, and by T5)

The unconjugated `K^RBM` is not bounded by `g(x)h(y)` with `∫ gh < ∞` on `(−∞, a]` (the Volterra
part `∂^{−m}(x,y)` is O(1) near the diagonal), and the host's TASEP trick (finite window `[L, a]`,
`fredholm_gap_eq_window`) disappears in the limit. Fix: conjugate level `n_i` by `e^{−iδz}`
(`δ > 0`), which does not change any minor (cycles cancel). Then for `i < j` the Volterra block is
`≤ C e^{(j−i)δ y} ≤ C e^{δ y}` (`x > y`, both `≤ a`), and the finite-rank block is
`≤ G(x) H(y)` with `G` Gaussian and `H` polynomial × `e^{jδy}`. So `|K̃(x,y)| ≤ g(x)h(y)` with `g`
bounded and `h ∈ L¹((−∞,a])`, and Hadamard gives `|minor_k| ≤ k^{k/2} ∏ g h`, an absolutely
summable series. The same weights, discretized (`(1+δ)^{−iz}`-type, combined with the host's `2^z`
conjugation), should give the κ-uniform bound for T5. Budget 1–2k inside M2b.

### 2.2 Why not "Schütz limit + continuum EM" (hybrid of T and W)
Taking the κ-limit of host `schutz_transition` gives M2a′ (§3.4) cheaply after T1–T4, but then M2b
must redo Eynard–Mehta in the continuum (6–10k). Taking the limit at the Fredholm level (T5) costs
less than that and avoids the continuum EM entirely.

## 3. Exact Lean statements (host/DOV vocabulary)

All of the following elaborate against the current tree (checked with `lake env lean` on a scratch
file importing `KPZIdentification.RBM.Formula.{Hitting,Biorthogonal}`,
`KPZDirectedLandscape.Fredholm.Core.Defs`, `KPZDirectedLandscape.TASEP.Law.Defs`,
`PathLaws.Frozen.DL.FiniteLastPassage.LastPassage`,
`PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal`, `Mathlib.RingTheory.Polynomial.Hermite.Basic`,
`Mathlib.Probability.Independence.Basic`; `sorry` bodies only in that scratch file). The new
definitions are designs for the M2 packets (not landed). They reuse the landed PK4 definitions
`rbmHeat`, `rbmPsi`, `rbmPhi`, `rbmInvDeriv`, `rbmHitTime`, `rbmWalk`, `rbmExpSteps`.

Conventions. Rows of the Brownian environment are `W : ℤ → C(ℝ, ℝ)` (as DOV
`SheetBrownianEnvironment` and `KPZIdentification.BLPPLandscape.environmentLaw`); NQR's
`G[(0,ℓ) → (t,n)]` is DOV `lastPassage` over the rows `ℓ, ℓ+1, …, n` in that order (DOV
`pathLength` traverses `f 0` first). Initial data `X0 : ℕ → ℝ` is read from index 1, nonincreasing
(NQR allow coincidences via the Skorokhod representation). Particle indices `n : Fin m → ℕ` are
strictly increasing and `≥ 1`. NQR Thm 2.1 uses `≥ a_j`, Thm 5.1 uses `> a_j`.

```lean
namespace KPZIdentification.RBM.Formula
/-- NQR's `G[(0, ℓ) → (t, n)]` over rows `ℓ, …, n` of the environment `W`. -/
noncomputable def rbmLastPassage (W : ℤ → C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) (ℓ n : ℕ) : ℝ :=
  PathLaws.DL.lastPassage (k := n - ℓ) (fun j : Fin (n - ℓ + 1) => W ((ℓ : ℤ) + j))
    ⟨(0, t), ht⟩

/-- NQR (1.1): `X_t(n) = min_{1 ≤ ℓ ≤ n} (X₀(ℓ) − G[(0, ℓ) → (t, n)])` (for `n ≥ 1`). -/
noncomputable def rbmPosition (W : ℤ → C(ℝ, ℝ)) (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : ℝ :=
  ⨅ i : Fin n, (X0 (i + 1) - rbmLastPassage W ht (i + 1) n)

/-- `L²({n₁, …, n_m} × ℝ)` restricted to `χ̄_a`: counting × Lebesgue on `{z ≤ a_j}`. -/
noncomputable def rbmGapMeasure {m : ℕ} (a : Fin m → ℝ) : Measure (Fin m × ℝ) :=
  (Measure.count.prod volume).restrict {z | z.2 ≤ a z.1}

instance {m : ℕ} (a : Fin m → ℝ) : SigmaFinite (rbmGapMeasure a) := by
  unfold rbmGapMeasure; infer_instance

/-- NQR Thm 2.1: `ψ_n(t, x) = t^{−n/2} (2πt)^{−1/2} e^{−x²/2t} H_n(x/√t)`. -/
noncomputable def rbmHermitePsi (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt t)⁻¹ ^ n * rbmHeat t x * aeval (x / Real.sqrt t) (hermite n)

/-- NQR Thm 2.1: `ψ̄_n(t, x) = t^{n/2}/n! · H_n(x/√t)`. -/
noncomputable def rbmHermitePsiBar (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt t ^ n / (n.factorial : ℝ) * aeval (x / Real.sqrt t) (hermite n)

/-- NQR (2.2), `K^RBM_t` in hitting form (indices `n : Fin m → ℕ`). -/
noncomputable def rbmHitKernel (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ)
    (u v : Fin m × ℝ) : ℝ :=
  -(if n u.1 < n v.1 then rbmInvDeriv (n v.1 - n u.1) u.2 v.2 else 0) +
    ∫ η, rbmHermitePsi t (n u.1) (η - u.2) *
      ∫ ω, (if rbmHitTime X0 η ω < n v.1 then
          Real.exp (η - rbmWalk η ω (rbmHitTime X0 η ω)) *
            rbmHermitePsiBar t (n v.1 - rbmHitTime X0 η ω - 1)
              (rbmWalk η ω (rbmHitTime X0 η ω) - v.2)
        else 0) ∂rbmExpSteps (n v.1)

/-- NQR Thm 5.1: `Ψ^n_k = ∂^k e^{t∂²/2} δ_{X₀(n−k)}` for all integers `k < n`. -/
noncomputable def rbmPsiInt (X0 : ℕ → ℝ) (t : ℝ) (n : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ k then rbmPsi X0 t n k.toNat x
  else ∫ y, rbmInvDeriv (-k).toNat x y * rbmHeat t (y - X0 (n + (-k).toNat))

/-- NQR Thm 5.1, `K^RBM_t` in biorthogonal form. -/
noncomputable def rbmBiorthogonalKernel (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ)
    (u v : Fin m × ℝ) : ℝ :=
  -(if n u.1 < n v.1 then rbmInvDeriv (n v.1 - n u.1) u.2 v.2 else 0) +
    ∑ k ∈ Finset.Icc 1 (n v.1),
      rbmPsiInt X0 t (n u.1) ((n u.1 : ℤ) - k) u.2 * (rbmPhi X0 t (n v.1) (n v.1 - k)).eval v.2

/-- M2b = NQR Thm 5.1. -/
theorem rbm_gap_eq_detOneSub_biorthogonal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (n : Fin m → ℕ) (hn : StrictMono n) (hn1 : ∀ i, 1 ≤ n i) (a : Fin m → ℝ) :
    ∃ h : KPZDirectedLandscape.Fredholm.IsAdmissible (rbmGapMeasure a)
        (rbmBiorthogonalKernel X0 t n),
      μ.real {ω | ∀ i, a i < rbmPosition (fun j => W j ω) X0 ht.le (n i)} =
        KPZDirectedLandscape.Fredholm.detOneSub
          (⟨_, h⟩ : KPZDirectedLandscape.Fredholm.Kernel ℝ (rbmGapMeasure a)) := by
  sorry -- (design; not proved)

/-- M2 = NQR Thm 2.1. -/
theorem rbm_gap_eq_detOneSub_hitting {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (n : Fin m → ℕ) (hn : StrictMono n) (hn1 : ∀ i, 1 ≤ n i) (a : Fin m → ℝ) :
    ∃ h : KPZDirectedLandscape.Fredholm.IsAdmissible (rbmGapMeasure a) (rbmHitKernel X0 t n),
      μ.real {ω | ∀ i, a i ≤ rbmPosition (fun j => W j ω) X0 ht.le (n i)} =
        KPZDirectedLandscape.Fredholm.detOneSub
          (⟨_, h⟩ : KPZDirectedLandscape.Fredholm.Kernel ℝ (rbmGapMeasure a)) := by
  sorry -- (design; not proved)

/-- The TASEP initial configuration `y_κ(ℓ) = ⌊√κ X₀(ℓ)⌋ − ℓ` (labels `0, …, N−1`). -/
noncomputable def tasepLowDensityConfig (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i)
    (N κ : ℕ) : KPZDirectedLandscape.TASEP.Config N :=
  ⟨fun i => ⌊Real.sqrt κ * X0 (i + 1)⌋ - (i : ℤ), by
    intro i j hij
    have h1 : X0 (j + 1) ≤ X0 (i + 1) := hX0 _ _ (by omega) (by simp; omega)
    have h2 : ⌊Real.sqrt κ * X0 (j + 1)⌋ ≤ ⌊Real.sqrt κ * X0 (i + 1)⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
    have h3 : (i : ℤ) < j := by exact_mod_cast hij
    simp only
    omega⟩

/-- M2a (route T) = NQR (1.2), GS15: the TASEP gap probabilities converge to RBM's. -/
theorem tasep_gap_tendsto_rbm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) {t : ℝ} (ht : 0 < t)
    {N m : ℕ} (n : Fin m → Fin N) (hn : StrictMono n) (a : Fin m → ℝ) :
    Tendsto (fun κ : ℕ => (KPZDirectedLandscape.TASEP.law ⟨(κ : ℝ) * t, by positivity⟩
        (tasepLowDensityConfig X0 hX0 N κ)).real
          {x | ∀ i, (κ : ℝ) * t + Real.sqrt κ * a i < (x.val (n i) : ℝ)}) atTop
      (𝓝 (μ.real {ω | ∀ i, a i < rbmPosition (fun j => W j ω) X0 ht.le ((n i : ℕ) + 1)})) := by
  sorry -- (design; not proved)

/-- Entries of the Schütz-type RBM density: `𝔉_k = (−∂)^{−k} p_t`, with
`(−∂)^{−1} f(ξ) = ∫_ξ^∞ f` (the κ → ∞ limit of host `schutzF`). -/
noncomputable def rbmSchutzEntry (t : ℝ) (k : ℤ) (ξ : ℝ) : ℝ :=
  if k ≤ 0 then (-1) ^ (-k).toNat * iteratedDeriv (-k).toNat (rbmHeat t) ξ
  else ∫ η in Set.Ioi ξ, (η - ξ) ^ (k.toNat - 1) / ((k.toNat - 1).factorial : ℝ) * rbmHeat t η

/-- M2a′ (routes W/L) = [War07, Prop. 8] in NQR orientation: the law of
`(X_t(1), …, X_t(N))` has density `det[𝔉_{i−j}(y_{rev i} − x_{rev j})]` on the chamber. -/
theorem rbm_transition_density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i < j → X0 j < X0 i) {t : ℝ} (ht : 0 < t)
    {N : ℕ} (A : Set (Fin N → ℝ)) (hA : MeasurableSet A) :
    μ.real {ω | (fun i : Fin N => rbmPosition (fun j => W j ω) X0 ht.le (i + 1)) ∈ A} =
      ∫ y in A ∩ {y | Antitone y}, Matrix.det (fun i j : Fin N =>
        rbmSchutzEntry t ((i : ℤ) - j) (y i.rev - X0 (j.rev + 1))) := by
  sorry -- (design; not proved)
end KPZIdentification.RBM.Formula
```

### 3.1 M2a (Route T) = `tasep_gap_tendsto_rbm`
NQR (1.2) / [GS15] for gap probabilities, fixed `N`. TASEP label `n i : Fin N` is RBM particle
`n i + 1`; `y_κ(ℓ) = ⌊√κ X₀(ℓ)⌋ − (ℓ−1)` is strictly decreasing for ordered data (the `−ℓ` shift
vanishes after scaling and handles ties). Proof plan T1–T4 of §2. The limit holds for every `a`
(not just continuity points): `RBM/TasepToRbm/Atomless.lean` proves directly that `rbmPosition` has no
atoms, so continuity from M2b is not needed. M2b and M2 hold with no hypothesis (`RBM/GapFormula/Main.lean`).

### 3.2 M2b = `rbm_gap_eq_detOneSub_biorthogonal` (NQR Thm 5.1)
Kernel `rbmBiorthogonalKernel`: `−∂^{−(n_j−n_i)} 1_{n_i<n_j} + ∑_{k=1}^{n_j} Ψ^{n_i}_{n_i−k} ⊗ Φ^{n_j}_{n_j−k}`;
`Ψ^n_k` for negative `k` (needed when `k > n_i`) is `∂^{−|k|} e^{t∂²/2} δ_{X₀(n+|k|)}`
(`rbmPsiInt`). Route T proof: `bfps_gap` + M2a(T) + T5 (limit of host `biorthogonalKernel`
determinants). Prop. 5.6 (landed) identifies the limit of `phiMode`: it suffices to show the limit
`Φ'` has degree `< n` and is biorthogonal to `Ψ` (limits of the discrete identities), then
`rbmPhi_spec` part 2 gives `Φ' = rbmPhi`; alternatively take the limit of `boundaryPolynomial`
and `newtonPoisson` directly ((5.5)).

### 3.3 M2 = `rbm_gap_eq_detOneSub_hitting` (NQR Thm 2.1), from M2b + M2c + M2d
Kernel `rbmHitKernel` = NQR (2.2) in the form of the last display of §5:
`−∂^{−(n_j−n_i)}(z_i,z_j) 1_{n_i<n_j} + ∫ dη ψ_{n_i}(t, η−z_i) E_η[e^{η−B_τ} ψ̄_{n_j−τ−1}(t, B_τ−z_j) 1_{τ<n_j}]`.
Assembly (1.5–3k): (i) `∑_k Ψ^{n_i}_{n_i−k}(x) Φ^{n_j}_{n_j−k}(y) = [∂^{n_i} e^{t∂²/2} G_{0,n_j} e^{−t∂²/2}](x, y)`
(corrected (5.8)); (ii) `G_{0,n_j}(η, ·)` by `rbmG_eq_integral_hitting` for `η ≠ X₀(1)` (a.e.);
(iii) `e^{−t∂²/2}` of `∂̄^{(−m)}(b, ·)` is `ψ̄_{m−1}(t, b − ·)` (use `rbmHeatPoly`, Mathlib
`Polynomial.hermite`); (iv) `∂^n p_t(x − η) = ψ_n(t, η − x)` (NQR (2.5); Mathlib
`deriv_gaussian_eq_hermite_mul_gaussian`, landed `iteratedDeriv_rbmHeat_sub`); (v) Fubini
between `dη` and the walk law; the minors of the two kernels agree pointwise only after these
identities, so prove equality of kernels, then transfer admissibility. `≥` vs `>`: continuity of
the law (from the formula) or prove both.

### 3.4 M2a′ (Routes W/L only) = `rbm_transition_density`
Schütz-type density `det[𝔉_{i−j}(y_{rev i} − X₀(rev j + 1))]`, `𝔉_k = (−∂)^{−k} p_t`,
`(−∂)^{−1} f(ξ) = ∫_ξ^∞ f` (`rbmSchutzEntry`). This orientation is the κ → ∞ limit of host
`schutz_transition` (`schutzF` for `k > 0` is a Poisson upper tail, for `k ≤ 0` the signed
differences `∑ (−1)^j C(k,j) p(d+j)`); it must be re-verified against [War07 Prop 8] before use.
Not needed on Route T.

## 4. Proved in Lean (this packet)

Directory `identification/KPZIdentification/RBM/Formula/`:

| File | Lines | Content |
| --- | --- | --- |
| `HPoly.lean` | 160 | `rbmAntideriv`, `rbmH X0 n k ℓ` (= `h^n_k(ℓ,·)`), derivative/barrier/degree lemmas, `eval_iterate_derivative_rbmH` (`∂^k h^n_ℓ(0, X₀(n−k)) = (−1)^k 1_{k=ℓ}`), level and data shifts |
| `HPolyIntegral.lean` | 35 | `eval_rbmH_eq_integral`: NQR (5.6) literally |
| `HeatPoly.lean` | 128 | `rbmHeatPoly s p = e^{(s/2)∂²} p` (Rem. 5.5), commutation with `∂` and with `(X − a)·` |
| `Gauss.lean` | 155 | `rbmHeat t x = (2πt)^{−1/2}e^{−x²/2t}`, Gaussian integrability of polynomials, `iteratedDeriv` = polynomial × kernel, integration by parts, Stein identity |
| `Biorthogonal.lean` | 160 | `rbmPsi`, `rbmPhi`, `integral_rbmHeat_mul_rbmHeatPoly` (`e^{t∂²/2}e^{−t∂²/2} = id` against the kernel), **Prop. 5.6** |
| `ExpWalk.lean` | 142 | `rbmExpSteps m` (`m` iid `Exp[1]`), `rbmWalk`, `rbmHitTime` (NQR's `τ`), `rbmHitPayoff`, first-step decomposition |
| `ExpWalkLaw.lean` | 116 | measurability, bounds, `integral_rbmHitPayoff_succ` (Markov property at step 1) |
| `GKernel.lean` | 117 | `rbmInvDeriv` (`∂^{−m}`), `rbmInvDerivExt` (`∂̄^{(−m)}`), `rbmG` (`G_{0,n}`), `rbmG_succ` (peel one `∂^{−1}`) |
| `GIdentity.lean` | 101 | Taylor identity `∑_k (x−X₀(m+1−k))^{m−k}/(m−k)! h^{m+1}_k(0,·) = (x−·)^m/m!` (any data); `rbmG_of_forall_lt` |
| `Hitting.lean` | 173 | **Prop. 5.7** and the counterexample at `x₁ = X₀(1)` |

Main statements (exact):

```lean
-- NQR Prop. 5.6
theorem rbmPhi_spec (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∀ k < n, (rbmPhi X0 t n k).natDegree ≤ n - 1) ∧
    (∀ k < n, ∀ ℓ < n,
      ∫ x, rbmPsi X0 t n k x * (rbmPhi X0 t n ℓ).eval x = if k = ℓ then 1 else 0) ∧
    ∀ Φ : ℕ → ℝ[X], (∀ ℓ < n, (Φ ℓ).natDegree ≤ n - 1) →
      (∀ k < n, ∀ ℓ < n, ∫ x, rbmPsi X0 t n k x * (Φ ℓ).eval x = if k = ℓ then 1 else 0) →
      ∀ ℓ < n, Φ ℓ = rbmPhi X0 t n ℓ

theorem integral_rbmPsi_mul_rbmPhi (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (n k ℓ : ℕ) :
    ∫ x, rbmPsi X0 t n k x * (rbmPhi X0 t n ℓ).eval x = if k = ℓ then 1 else 0

-- NQR Prop. 5.7 (5.10)
theorem rbmG_eq_integral_hitting (X0 : ℕ → ℝ) (n : ℕ)
    (hX : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → X0 j ≤ X0 i) (x₁ x₂ : ℝ) (hx₁ : x₁ ≠ X0 1) :
    rbmG X0 n x₁ x₂ = ∫ ω, (if rbmHitTime X0 x₁ ω < n then
        Real.exp (x₁ - rbmWalk x₁ ω (rbmHitTime X0 x₁ ω)) *
          rbmInvDerivExt (n - rbmHitTime X0 x₁ ω) (rbmWalk x₁ ω (rbmHitTime X0 x₁ ω)) x₂
      else 0) ∂rbmExpSteps n
```

Definitions: `rbmPsi X0 t n k x = iteratedDeriv k (fun y => rbmHeat t (y − X0 (n − k))) x`
(`∂^k e^{t∂²/2} δ_{X₀(n−k)}`), `rbmPhi X0 t n k = rbmHeatPoly (−t) (rbmH X0 n k 0)`
(`e^{−t∂²/2} h^n_k(0,·)`), `rbmG X0 n x₁ x₂ = ∑_{k<n} rbmInvDeriv (n−k) x₁ (X0 (n−k)) · h^n_k(0,x₂)`.
The walk is realized on `m` iid `Exp[1]` steps (`Measure.pi`, as the host's `geometricSteps`);
`(τ, B_τ)` on `{τ < n}` depends only on the first `n − 1` steps, so this is NQR's walk.
Proof of 5.7: induction on `n` with a clamped (bounded) payoff; first-step analysis
(`integral_rbmHitPayoff_succ`) matches `rbmG_succ`; when `x > X₀(1)` the walk stops at once and
the Taylor identity `rbmG_of_forall_lt` (here ordering is used) closes the step; a.e. the steps are
nonnegative, so the clamp is invisible.

## 5. Suggested packets after PK4
* PK-M2a(T): T1–T4 (TASEP Poisson clocks ≅ host law; min-plus formula; Poisson invariance
  principle; LPP continuity), target `tasep_gap_tendsto_rbm`. 6–12k.
* PK-M2b(T): T5 + admissibility (§2.1), target `rbm_gap_eq_detOneSub_biorthogonal` (with
  M2a as a named input until landed). 5–9k.
* PK-M2d-assembly: §3.3, target `rbm_gap_eq_detOneSub_hitting` from M2b. 1.5–3k.

## Audit addendum (PK4 audit, 2026-12-19)

- **Defect 1 is a convention issue on a null set, not a mathematical error.**
  - NQR take ∂^{−1}(x,y) = 1_{x>y} but use τ with `≥`, so (5.10) as printed fails only at x₁ = X₀(1) (Lean:
    `rbmG_ne_integral_hitting_at_barrier`).
  - ∂^{−1}δ_a is defined only almost everywhere. That point is Lebesgue-null under ψ_{n_i}(t, η−z) dη, so nothing
    downstream depends on it.
- **T5 risk (resolved 2026-12-19: proved in `RBM/UniformBound/`, audit PASS).** The kernel-level TASEP→RBM Fredholm limit for general initial data is NOT standard. NQR decline to
  prove it ("trace class convergence of the kernels"). This is new rigour and the main risk of the route.
  - It needs uniform-in-κ bounds on (−∞, a].
  - Those in turn need Poisson local-CLT bounds for differences of all orders, including the large-deviation tail
    beyond √κ.
  - The process-level limit is standard: Glynn–Whitt 1991; Gorin–Shkolnikov 2015; Baryshnikov 2001;
    Gravner–Tracy–Widom 2001.
- **T1 risk (resolved 2026-12-19: proved in `RBM/TasepToRbm/`, audit PASS; only the grid form is needed).** The host's `TASEP.law` is a Poisson(Nt) count with ordered uniform labels. Obtaining independent
  per-particle clocks with time order from it is a Poisson colouring theorem, not a lemma.
