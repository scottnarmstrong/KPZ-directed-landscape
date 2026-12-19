# U7 plan: Dauvergne 2024 (Wiener densities) for DZ Lemma 2.8 (design study, 2026-12-19)

Companion to GRAPH.md and SCOPE.md (same directory). This is a reading and design study, not an audited
source-node database. Line numbers are line numbers in the pinned text files below. Lean sizes are new
lines, low–high, by analogy with the DOV package and the host.

## 0. Sources (data, read-only)

| Key | File | Version |
| --- | --- | --- |
| dz | scratchpad/scope-dz/dl/dz.txt | Dauvergne–Zhang arXiv:2412.13032v3 |
| dau | scratchpad/ak4graph/papers/2302.00097.txt | Dauvergne, *Wiener densities for the Airy line ensemble*, arXiv:2302.00097v4 (= [Dau24], PLMS 129(4) e12638, 2024; dz 2844) |
| chh | scratchpad/ak4graph/papers-fetch/chh.txt (fetched now) | Calvert–Hammond–Hegde arXiv:1912.00992**v1** (= [CHH23], Astérisque 441; dz 2832). Theorem numbering checked only against v1 |
| dv21a | scratchpad/ak4graph/papers-fetch/dv21a.txt (fetched now) | Dauvergne–Virág, *Bulk properties of the Airy line ensemble*, arXiv:1812.00311v4 (= dau's ref [21]) |

## 1. What DZ use, and whether CHH23 is enough (task 1)

### 1.1 The cited statement

dz 738–741, **Lemma 2.8** ([Dau24, Cor 1.3]): fix a < b. The law ν of A(t) − A(a), t ∈ [a, b], is absolutely
continuous with respect to the law μ of Brownian motion on [a, b] with B(a) = 0, and dν/dμ ∈ L^∞(μ).

- A is the **parabolic** Airy₂ process (the top line of the parabolic Airy line ensemble). Dau24 Remark 1.5
  (dau 233–236) says Cor 1.3 is **false** for the stationary A(x) + x².
- "Brownian motion" means **variance 2**. dz does not say so, but dau 107–109 does, and with variance 1 the
  laws would be mutually singular. The Lean statement must use the package's `scaledPathLaw 2 standardWienerPathLaw`.
- dau Cor 1.3 (dau 186–191) is stated for k lines and t ≥ 1: X_{k,t} ≤ e^{O_k(t³)}. DZ need only k = 1.
  Remark 1.2 (dau 132–136) gives shorter windows by restriction and other locations by stationarity.
- dz 743–745 then remarks that CHH23's L^p, p < ∞, bound "would also suffice".

### 1.2 Every use in DZ

Lemma 2.8 appears **only in §4**, the proof of Prop 3.11 (branching-point estimate). Line 832 cites
Lemma 2.7 (the soft comparison), not 2.8. Lemma 2.7 is used only in Prop 3.1 / Lemma 3.2, which the
recommended GRAPH form removes.

Setup at dz 1266–1272. M_i(x) = M(x, t; y_i, 1), i = 1, 2. By Prop 3.1 and the symmetries of L,
x ↦ (1−t)^{−1/3} M_i((1−t)^{2/3}(x − y_i)) is a parabolic Airy₂ process. Here t ∈ [θ, 1−θ] (Prop 3.9,
dz 963), so after rescaling the windows have length between 2 and 2θ^{−2/3}. The window position z₊ lies
in [−|log r| − 1, |log r| + 1]. Stationarity of A + x² turns "Airy₂ on [z₊ − 1, z₊ + 1]" into
"Airy₂ on [−1, 1] plus the drift −2z₊x". That is why DZ always speak of "BM with drift in
[−C|log r|, C|log r|]".

| # | Place | What is compared | Size of the target event |
| --- | --- | --- | --- |
| 1 | Lemma 4.2, dz 1307 | P[E1∖E1′], P[E2∖E2′] | Brownian prob ≤ exp(−c log⁵ r) (tail events) |
| 2 | Lemma 4.2, dz 1309–1313 | P[E1′ ∩ E2′]: replace M1 − M1(z₊) on [z₊−1, z₊+1] by BM B3 with drift ≤ C\|log r\|, then Lemma 4.3 | Brownian prob ≤ C r^{4/3} log^{44} r (**main term**) |
| 3 | Lemma 4.4, dz 1370 | P[E3 ∩ E2 ∖ E3′] | Brownian prob ≤ exp(−c log⁵ r) (tail) |
| 4 | Lemma 4.4, dz 1376–1387 | M2 **conditioned on E1 ∩ E2** (probability ≥ r^{10} by hypothesis), replaced by "BM with drift conditioned on an event of probability ≥ c r^{10}", then Lemma 4.5 with ε = 2 log^{10}(r) r^{1/3} | Lemma 4.5 output ε^δ |

Prop 3.11 (dz 1478–1484) needs P[A1 ∩ A2 ∩ D12 ∩ I ≠ ∅] ≤ r^{4/3+δ} polylog on each of about r^{−2/3}
windows, for some δ > 0.

### 1.3 Verdict: CHH23 suffices. The prior doubt is unfounded

CHH23 Theorem 1.1 (chh 258–263, v1) gives, for d ≥ 1, every Borel A ⊂ C([−d, d]) vanishing at −d, and
ε = B(A) < ε₀(d):

    P(L − L(−d) ∈ A) ≤ ε · exp(G d (log ε⁻¹)^{5/6}),   L = 2^{−1/2}·Airy₂ − x² (standard-BM normalisation).

Hence ν(A) ≤ C_η μ(A)^{1−η} for every η > 0, which is equivalent to dν/dμ ∈ L^p for all p < ∞. dau (3),
at dau 169–176, restates it. Checking each use:

- **Uses 1 and 3 (tails).** A superpolynomially small Brownian probability stays superpolynomially small
  after the power 1 − η. Nothing changes. The doubled-side processes are handled the same way, because
  (M, B1, B2) are independent and, by Jensen, ∫ μ(S_b)^{1−η} λ(db) ≤ (μ⊗λ(S))^{1−η}.
- **Use 2 (main term).** This becomes C_η (r^{4/3} log^{44} r)^{1−η}. Prop 3.11 then gets
  r^{−2/3} · r^{4/3(1−η)} · r^{δ₄.₅} = r^{2/3 + δ₄.₅ − 4η/3}. Choose η < 3δ₄.₅/8. Here δ₄.₅ > 0 is the
  inexplicit Lemma 4.5 exponent, so **η must be arbitrarily small**. A single fixed p does not obviously
  suffice; "all p < ∞", which is what CHH give, does.
- **Use 4 (the r^{10} conditioning; the analyst's concern).** Conditioning on G = E1 ∩ E2 multiplies any
  density bound by at most P(G)^{−1} ≤ r^{−10}:

      Law(Y | G)(S) ≤ P(G)^{−1} ν(S),   Y = M2(· + z₊) − M2(z₊).

  The proof of Lemma 4.5 (dz 1398–1477) is pathwise in Y. It needs only two facts:
  - (i) μ_D(E*ᶜ) ≤ ε^{K} for the good event E* of Y-paths. K is *arbitrary*: P[E*ᶜ] ≤ ε^{−2} p_H^{log₂(1/ε)/2}
    and p_H → 0 as H → ∞, uniformly for D < ε^{−1/4}.
  - (ii) sup_{y ∈ E*} P_X[X < y + ε on [0,1]] ≤ ε^{δ₀}, using only X ⊥ Y.

  So P[X < Y + ε | G] ≤ r^{−10} C_η μ_D(E*ᶜ)^{1−η} + ε^{δ₀} ≤ r^{−10} r^{K(1−η)/3} + ε^{δ₀}. Take K > 40.
  The polynomial factor r^{−10} is beaten by a Brownian probability that is a power of ε with arbitrary
  exponent. **L^∞ is not needed here.**

Conclusion: dz's remark is correct, with one caveat. Lemma 4.5 must be restated so that it takes a density
hypothesis instead of "E measurable w.r.t. Y" (see 1.5). With CHH, the main-term η-loss is absorbed by δ.

### 1.4 Something weaker than both suffices: drift-mixture domination (U7m)

Since DZ only ever compare to "BM with drift ≤ C|log r|", the following is enough for all four uses.

**(U7m)** For each ℓ > 0 there are C < ∞, c > 0 and a probability measure ρ on ℝ with ρ{|σ| > u} ≤ C e^{−cu}
such that, for all Borel U ⊂ C₀([0, ℓ]),

    P(A(·) − A(0) ∈ U) ≤ C ∫ P(W + σ·id ∈ U) ρ(dσ),    W a variance-2 BM.

How each use goes through:
- Use 2. Split |σ| ≤ C′ log(1/r), where Lemma 4.3 applies with D = C″ log(1/r), from the complement, which
  has mass ≤ r^{cC′}.
- Uses 1 and 3. Uniform Brownian bounds over |σ| ≤ C′ log(1/r), plus the same r^{cC′} remainder.
- Use 4. Law(Y | G) ≤ r^{−10} C ∫ Law(W + σ·) ρ(dσ), then the pathwise Lemma 4.5′.
- No η-loss anywhere.

(U7m) is not L^p in general: ∫ e^{σW(ℓ)/2 − σ²ℓ/4} ρ(dσ) is in L^p(μ) only if ρ has Gaussian tails with a
large enough constant. It is a genuinely different and weaker statement. **It is provable from Dau24 §3
alone (Theorem 2.6 below), with no §4–§5, no sharp constants and no cubic lower tail.** That makes it about
3–4× cheaper than the literal route (§4). It changes the statement DZ §4 consumes, so it **needs an author
ruling**, in the same class as U6-blpp.

### 1.5 DZ-side defects found (for U10, independent of the U7 choice)

1. **Lemma 4.4 → 4.5 hand-off (dz 1381–1385).** "Replace M′2 with a BM with drift, conditioned on an event of
   probability ≥ c r^{10}" is not literally true even with L^∞. Law(Y | G) has density
   ρ_Y(y) P(G | Y = y)/P(G) ≤ K/P(G), which is not an indicator. Two fixes:
   - randomise: Ẽ = {U ≤ g(Y)/sup g}, with U uniform and independent;
   - better for Lean, restate **Lemma 4.5′**: for any law ν of Y with ν(E*ᶜ) ≤ η, P[X < Y + ε] ≤ η + ε^{δ₀}.

   This is needed for every U7 variant. Cost +0.3–0.8k inside U10.
2. Window lengths are up to 2θ^{−2/3}, with drift shift up to 2(|log r| + 1). U7 must be stated for every
   fixed ℓ, and the consumer must apply stationarity (DAU-STAT below).
3. Variance 2 is implicit (1.1).

## 2. Reconstruction of Dau24 Cor 1.3 for k = 1 (task 2)

### 2.1 What of the paper is needed

**Needed** (k = 1, one fixed window length ℓ, internal time t ≥ max(1, ℓ)):
- §2: definitions and Gibbs, Lemmas 2.1–2.4.
- §3 up to Theorem 1.8 (dau 706–1201).
- §4.1–4.2: Lemmas 4.1–4.3, Cor 4.4, Lemma 4.5, Prop 4.6 / Lemma 4.7 (dau 1401–2039).
- §5: Lemma 5.1, Cor 5.2 (dau 2074–2282).
- §7: Cor 1.3 proof (dau 2696–2701).
- §8: appendix proofs of Lemma 4.5 (dau 2949–3130).

**Not needed:**
- Theorem 1.1's lower bound (§6, dau 2283–2690).
- §3.1 / Theorem 3.8 (dau 1203–1400).
- Cor 4.8, Cor 1.4, Cor 1.6, Prop 7.3.
- Lemma 2.5 (trivial for k = 1, since P_{0,t}(x, y, −∞) = 1).
- Lemma 3.4 / 3.5's long-window line-2 increments, if the modification in 2.5(b) is used.

### 2.2 External inputs ("tail bounds on the Airy point process and the Brownian Gibbs property", dau 27–28, 450–452)

| Input | dau | Exact form needed (k = 1) | Sharp constant needed? |
| --- | --- | --- | --- |
| I1 Brownian Gibbs property of the parabolic ALE, variance 2 | 639–650 | top line on any [a, b] given everything outside | — |
| I2 Stationarity / time reversal (8) | 494–500 | path-level, for the top two lines | — |
| I3 Upper one-point tail, Lemma 2.1 | 525–562 | P(A₁(0) > m) ≤ c e^{−(4/3)m^{3/2}} | **yes**: any constant κ > 2/3 works, but κ ≤ 2/3 breaks Lemma 4.7 (2.4) |
| I4 Lower one-point tail, Lemma 2.2 with k = 2 | 564–577 | P(A₂(0) < −m) ≤ 2 e^{−d m³} | **cubic power is essential** for Lemma 4.7's event E and Cor 4.4 (2.4). Proof: dv21a Thm 3.1 (6) (dv21a 566–700) via the Dumitriu–Edelman tridiagonal GUE model and Ledoux–Rider |
| I5 Monotone coupling, Lemma 2.4 (CH14 Lemmas 2.6, 2.7) | 652–661 | one bridge; walls g₁ ≤ g₂ with values in ℝ ∪ {−∞}, so walls on J ⊊ [s, t] are allowed | — |
| I6 Two-point / modulus tails for A₂ and A₁ (Lemmas 2.3, 3.4, 3.5) | 579–618, 960–1091 | Gaussian-tailed oscillation; constants up to e^{O(s³)} | no |

### 2.3 Step-by-step proof (k = 1, A = A₁, lower boundary A₂)

**S1. η and L** (dau 706–760, (11)–(13)).
- B: resample A₁ on [0, t] as a free bridge. η = Z^{−1}·Law(B), where Z = P_{0,t}(A₁(0), A₁(t), A₂|[0,t]).
- B^s: A₁ on [−s, s] is a bridge conditioned to avoid A₂ only on J = [−s, 0] ∪ [t, s]. Since J is closed,
  B^s(0) > A₂(0) and B^s(t) > A₂(t) almost surely.
- η_s = X_s·Law(B^s), with X_s = Q_s / Q′_s, where Q_s = P_{−s,s}(A(±s), A₂, J) and Q′_s = P_{−s,s}(A(±s), A₂).

**S2. Lemma 3.1** (dau 763–840): η = η_s and E_{F_s}[1/Z] = 1/E_{F_s}[Z(B^s)] = X_s.
- Proof: Gibbs on [−s, s] plus the Markov decomposition of a Brownian bridge at the two times 0 and t.
- Integrating the middle piece against 1_{NI[0,t]} produces Z.
- Consequence used later: E[g(A₁(0), A₁(t), A₂)/Z] = E[X_s · E_{F_s} g(B^s(0), B^s(t), A₂)] for every g ≥ 0.

**S3. Lemma 3.3** (dau 858–895): Cameron–Martin for a bridge on [−s, s], conditioned on NI(g, J), shifted by
the piecewise-linear f^{α,β}.
- f^{α,β} vanishes at ±s and equals α + β on [0, t].
- The density ratio is the explicit Gaussian factor (21) in B(0) − x and B(t) − y. Upward shifts preserve NI.

**S4. Lemma 3.2** (dau 841–958): E_{F_s}[Z(B^s)] ≥ exp(−c(D² + MD)/s − cs), where
D = √t + osc_{[0,t]} A₂ and M = s + osc_{[−s,s]} A₂ + |A₁(s) − A₁(−s)|.
- (23) lift by z = D + 1. Then any (x, y) ∈ O gives Z(x + z, y + z) ≥ P(‖BB‖_∞ ≤ ½) ≥ e^{−ct}.
- (24) S3 applied with α = 1, β = D.
- μ_B(A_{2M+3}) ≥ e^{−cs}, by domination by bridges from raised endpoints (Lemma 2.4) and a tube estimate.

**S5. Lemmas 3.4, 3.5** (dau 960–1091): P(D > a) ≤ e^{ct³ − a²/(320t)} and P(M > a) ≤ e^{cs³ − a²/(320s)}.
- Lemma 3.4 is a two-point bound for line k.
- Its proof needs Gibbs for the top-k block, Lemmas 2.4 and 2.5, and the tails I3/I4 for line k = 2.

**S6. Cor 3.6** (dau 1092–1145): P(X_s ≥ 1/ε) ≤ e^{O(s³)} ε^{d√(s/t)}. With s = 4d^{−2}t, η is finite with
η(C^ℕ) ≤ e^{O(t³)}.

**S7. Theorem 1.8** (dau 1146–1196). L = η/η(C^ℕ).
- Part 2: Gibbs property of L on {1..ℓ} × [a, b].
- Part 3: P(L ∈ C_>) ≥ e^{−O(t³)}, and L | C_> =d A.

**S8. Lemma 4.1** (dau 1420–1532). For k = 1, M^s = B^s (the extra NI(−∞, [0, t]) is vacuous). Then
B^s ≤_st A by Lemma 2.4 (wall on J versus wall on [−s, s]). Hence P(B^s(r) > m + r²) ≤ c e^{−(4/3)m^{3/2}}
for r ∉ (0, t), using I3 and stationarity.

**S9. Lemma 4.2** (dau 1534–1606): P(L₁(r) > m + r²) ≤ exp(−(4/3)m^{3/2} + c√t m^{5/4}).
- Hölder through the survival function of X_s (S6, for **all** s ≥ 2t, with explicit s-dependence).
- Optimise at s ≈ m^{1/2}.

**S10. Lemma 4.3 and Cor 4.4** (dau 1614–1663).
- Lemma 4.3: transfer A → L for events on lines ≥ 2, with loss e^{c√t log^{5/6}(1/ε)}.
- Cor 4.4: P(min_{[−λ,λ]} L₂(r) + r² ≤ −m) ≤ λ e^{−d m³}. Needs I4 and a mesh modulus for A₂.

**S11. Lemma 4.5** (dau 1672–1740; proofs 2949–3130). Bridge from (0, x) to (λ, −λ² + y) above the parabola
−s². Energies J, E come from the least concave majorant (tangent lines at √x and λ − √y).
- 4.5.1 (upper bound): mesh Π, χ² tail (83), discrete Dirichlet minimiser g_Π.
- 4.5.2 (with a dip of size a at time t): from 4.5.1 plus Gaussian algebra.
- 4.5.3 (lower bound): Cameron–Martin for a C¹ concave shift h, pathwise integration by parts, and a
  1/4-tube.

**S12. Prop 4.6 / Lemma 4.7 for k = 1, ℓ = 1** (dau 1741–2039):

    P(L₁(σ) ≥ m, L₁(σ) − L₁(σ̂) ≥ a) ≤ exp(−a²/4t − ⅔(m⁺)^{3/2} − ⅔((m−a)⁺)^{3/2} + E(a, m, t)).

- Base case ℓ = 2: S9.
- Step 1: split L₁(0) into unit bins D_n, (46)–(47).
- Step 2: event E with P(Eᶜ) ≤ e^{−γ²} (uses S9 and S10). On E, Gibbs for L on {1} × [0, γ^{2/3}] (S7)
  and Lemma 2.4 give L₁ ≥_st B̃, a bridge above f = −s² − √β γ^{2/3} on [t, γ^{2/3}].
- Step 3: the ratio (51), bounded by S11 4.5.2 (numerator) and 4.5.3 (denominator), gives (49).
- For k = 1 the products over i < ℓ are empty, and Step 4 (r = t) is vacuous (D^t₀ is the whole space).
- σ = t comes from time reversal of L: L(r) + r² =d L(t − r) + (t − r)².

**S13. Lemma 5.1** (dau 2094–2245), with L = L^{t+2,1}. Y is the density of (A(1), A(t+1), A|[1,t+1]).
- (1) Y ≤ exp(−d|inf g|³ 1(inf g ≤ −ct²) + ct³), from S10.
- (2) Y ≤ exp(−(x−y)²/4t − ⅔[(x⁺)^{3/2} + (y⁺)^{3/2}] + O(t³ + √t(|x|^{5/4} + |y|^{5/4}))): bin
  (L(0), L(t+2)), Gaussian kernels, S12, S10, then optimise (57).

**S14. Cor 5.2 and Cor 1.3** (dau 2246–2282, 2696–2701).
- X(f) = ∫ Y(x, x + f(t), f) √(4πt) e^{f(t)²/4t} dx. The Gaussian factor cancels **exactly** against the
  −(x−y)²/4t in S13(2).
- What remains is ≤ exp(ct³ + c√t u^{5/4} − u^{3/2}/3), with u = Tf(0) + Tf(t), which is bounded in f.

### 2.4 Constant sensitivity (why the literal route is expensive)

- **The Gaussian constant 1/(4t) must be exact** (S12 → S13 → S14). A density bound C e^{−δ²/4t} for the
  increment cannot come from a tail bound with the same constant: integration by parts leaves a factor
  (1 + |δ|). Some extra decay is needed, and in Dau24 it comes from the ⅔ m^{3/2} terms.
- **The upper-tail constant must exceed 2/3.** In Lemma 4.7, bin n has probability ≤ e^{−κ(m+n)^{3/2}}
  (base case), and the conditional drop bound (49) contains +⅔(m+n)^{3/2}. Their product is
  e^{−(κ−⅔)(m+n)^{3/2}}, and the remaining decay must kill errors of order √t m^{5/4}.
  - The package's Airy-limit tails have an unspecified d (`detrended_clock_top_tails`).
  - The package's finite-n BLPP bound has the sharp 4/3 (`brownian_bulk_upper_tail_three_halves`). Use that
    one through the weak limit.
- **The lower tail of line 2 must be cubic.** Event E needs P(L₂ + s² < −√β γ^{2/3} somewhere on a window of
  length 2γ^{2/3}) ≤ e^{−γ²}, i.e. exponent (γ^{2/3})³ = γ². A 3/2-power tail would force the floor shift up
  to γ^{4/3}, and then the error √x·shift ≈ γ² is as large as the main term.
  - The package has only 3/2-power lower tails, for the top line (`detrended_clock_top_lower_tail`,
    `brownian_bulk_lower_tail`), and exponential rank tails for line i (`detrended_clock_rank_tail`).
  - **There is no cubic tail anywhere.** This is the hidden large input of the literal route.

### 2.5 Simplifications valid for k = 1 and a fixed window

- (a) Lemma 2.5 is trivial. Lemma 4.1 is a one-line domination. Lemma 4.7 Step 4 is vacuous. The products
  over i < ℓ in Step 3 disappear. Lemma 4.5.3 is needed for one bridge only.
- (b) **Remove M and Lemma 3.4 entirely.** In Lemma 3.2, M only serves to bound B^s(0) − A₁(−s) and
  B^s(t) − A₁(s) on an event of F_s-conditional probability ≥ e^{−cs}. Replace it as follows.
  - Let Δ_s be the F_s-measurable conditional ½-quantile of max(A₁(0) − A₁(−s), A₁(t) − A₁(s)). By
    B^s ≤_st A₁ given F_s (Lemma 2.4, decreasing event), μ_B(A_{Δ_s}) ≥ ½.
  - P(Δ_s > h) ≤ 2P(A₁(0) − A₁(−s) > h or A₁(t) − A₁(s) > h). Since A₁(0) − A₁(−s) = Ã₁(0) − Ã₁(−s) + s²,
    this is Gaussian with proxy O(s), by the package's top-line increment bound (`dv_airy_top_increment_tail`,
    all durations, uniform constants).
  - Then X_s ≤ (2/p_t) exp(((1+D)² + 2(1+D)Δ_s)/s). The tail argument of Cor 3.6 goes through unchanged,
    uniformly in s.
  - Only D (a **fixed** window [0, t] for line 2) needs line-2 increments. The package's short-time modulus
    for line k plus a finite union handles it.
  - No two-line Gibbs, no Karlin–McGregor, no line-2 long increments, no line-2 lower tail **in §3**.
  - The cubic lower tail I4 is still needed in §4–§5 (S10) for the literal statement.

### 2.6 Theorem (U7m) from §3 alone, with proof

Fix ℓ > 0. Put t = ℓ + 1 and choose s ≥ s₀(ℓ).

1. **(N1) Gibbs on [0, t].** Conditionally on the exterior, A₁|[0,t] is a free bridge conditioned on NI(A₂).
   So P(A₁ − A₁(0)|[0,ℓ] ∈ U | ext) ≤ β_Δ(U)/Z, where β_δ is the [0, ℓ]-prefix of a variance-2 bridge
   0 → δ on [0, t] and Δ = A₁(t) − A₁(0).
2. **(N2) Prefix versus drifted BM.** β_δ and Law(W + (δ/t)·) have the same mean, given W(ℓ) both are the
   same bridge, and Var W(ℓ) is 2ℓ(t − ℓ)/t versus 2ℓ. So dβ_δ/dLaw(W + (δ/t)·) ≤ √(t/(t − ℓ)).
   (Package: `map_prefixPath_brownianBridgeLaw_eq_withDensity_provider`.)
3. **(N3)** Hence P(… ∈ U) ≤ √(t/(t−ℓ)) ∫ P(W + (δ/t)· ∈ U) m(dδ), where m(B) := E[Z^{−1}; Δ ∈ B].
4. **(N4) Lemma 3.1 core.** m(B) = E[X_s · P_{F_s}(B^s(t) − B^s(0) ∈ B)]. In particular m(ℝ) = E X_s.
5. **(N5) Lemma 3.2 with 2.5(b).** X_s ≤ (2/p_t) exp(((1+D)² + 2(1+D)Δ_s)/s), where
   p_t = P(‖BB_{[0,t]}‖_∞ < ½) > 0.
6. **(N6) Tails.**
   - D is Gaussian-tailed: fixed window, package line-2 modulus.
   - Δ_s − s² is Gaussian with proxy O(s).
   - By Hölder, E X_s² < ∞ once s ≥ s₀ (the coefficients 1/s and 1/√s beat the fixed Gaussian constants).
7. **(N7) Drift tails.** m(|δ| > u) ≤ ‖X_s‖₂ P(|B^s(t) − B^s(0)| > u)^{1/2}.
   - Given F_s, free bridge ≤_st B^s ≤_st A₁|[−s,s] (Lemma 2.4, both directions).
   - So P(|ΔB^s| > u) ≤ C e^{−c u^{3/2}}, from the package's 3/2-power one-point tails of A₁ at 0, t, ±s,
     plus Gaussian bridge tails.
8. **(N8)** Take ρ = law of δ/t under m/m(ℝ), and C = √(t/(t−ℓ))·m(ℝ). ∎

Then by stationarity, A(a + ·) − A(a) =d A(·) − A(0) − 2a·. This is the **quantitative version of the
package's own soft proof**: `airy_top_rows_centered_segment_ac` (AiryBrownianSliceAbsoluteContinuity.lean:347)
uses exactly the Gibbs-window-plus-prefix-density structure, without the 1/Z control.

## 3. Inputs versus existing Lean (task 3)

Package = `contrib/DirectedLandscapeDOV` (namespace `PathLaws.DL`). Host = `lean/KPZDirectedLandscape`.

| Need | Existing declaration (file:line) | Status / gap |
| --- | --- | --- |
| ALE object | package P : ProbabilityMeasure LineEnsemble with hypotheses (padded melon limit `hpad, hQ`, `hstrict`, rectangle fdd `hrect`); DL rows = top line via the sheet coupling (GRAPH U5b) | EXISTS as hypotheses; U7 should be stated for such P |
| I1 Gibbs, top block on [a, b] | `melon_limit_topBlock_gibbs` (LastPassage/CHMelonLimitGibbs.lean:272): kernel K = (G A)⁻¹ G.restrict A with variance 2, 0 < G A a.s., joint law = exterior ⊗ K, condDistrib | EXISTS (m = 0 gives the top line) |
| Soft AC (DZ Lemma 2.7, first half) | `airy_top_rows_centered_segment_ac` (AiryBrownianSliceAbsoluteContinuity.lean:347), `gibbs_bridge_centered_prefix_ac` (BrownianGibbsBridgePrefixAC.lean:82) | EXISTS (template for N1–N3) |
| Bridge prefix density | `map_prefixPath_brownianBridgeLaw_eq_withDensity_provider` (Brownian/BridgeDisintegration.lean:446) | EXISTS (N2) |
| Bridge two-time Markov split | BridgeDisintegration (endpoint disintegration, prefix density), AiryBridgeConcatenatedLaw (row concatenation) | PARTIAL: a two-interior-time split [−s,0] / [0,t] / [t,s] must be assembled |
| I5 monotone coupling | `brownian_avoiding_bridge_ordered_coupling` (BrownianAvoidingBridgeMonotone.lean:140; full interval, continuous walls f ≤ g, n+1 lines), `…_no_wall` (:328), `…_no_wall_to_wall` (:387); strip versions (CHStripBridgeMonotone.lean:172; CHMeasurableWallStripCoupling.lean:411, 446; strips [0,1] ∪ [T−1,T] only); `exists_closed_coupling_of_marginal_tendsto` (Measure/WeakClosedCoupling.lean:19) | PARTIAL: J = [−s,0] ∪ [t,s] versus [−s,s]. Cheapest path: walls g_K = A₂ − K·dist(·, J) ↑ events, total-variation convergence of the conditioned laws, closed coupling limit |
| Bridge tube | `ch_bridge_chord_tube_uniform_lower` (CHUniformChordTube.lean:15), `ch_equal_endpoint_bridge_scaled_tube_mass`; host `measure_window_tube_pos` (Brownian/Support/WindowTube.lean:99) | EXISTS (variance-2 rescale needed) |
| Cameron–Martin, Lemma 3.3 | host `map_addClippedDrifts_eq_withDensity` (Brownian/Tilt/Clipped.lean:148): two-sided Wiener, piecewise drifts, host carrier | PARTIAL: needs the bridge version on the package carrier C(Icc a b); for piecewise-linear shifts it reduces to a finite-dimensional Gaussian ratio at times 0, t plus the bridge Markov split |
| Cameron–Martin for C¹ concave h, Lemma 4.5.3 (literal only) | — | MISSING (pathwise integration by parts; no stochastic integral needed) |
| I2 stationarity / reversal | `actual_top_rows_time_symmetries` via `actual_centered_pair_increment_symmetries` (DVAiryPairIncrementSymmetries.lean:19): path-level shift with parabola and reflection for the top rows; `airy_actualTopRow_stationary_ergodic` (AiryActualTopRowLaw.lean:360) | EXISTS for A; reversal for **L** (literal S12) MISSING |
| D tail (line 2, fixed window) | `dv_airy_short_time_increment_tail` (DVAiryPreliminaryIncrements.lean:261; every line k, s < 1), `dv_airy_preliminary_modulus` (DVAiryPreliminaryModulus.lean:235; Gaussian random modulus on unit intervals, line k) | EXISTS (finite union wrapper) |
| Top-line long increments (Δ_s) | `dv_airy_top_increment_tail` (DVAiryTopLongIncrements.lean:275; all durations, uniform C, d) | EXISTS |
| One-point 3/2 tails, top line | `detrended_clock_top_tails` (DVAiryTopClockTails.lean:538; both tails, unspecified d) | EXISTS (enough for U7m) |
| I3 sharp 4/3 upper tail | `brownian_bulk_upper_tail_three_halves` (BrownianConcreteUpperTail.lean:164; finite-n BLPP e^{−(4/3)m^{3/2}}); `physical_airy_positive_integral_tail_fixed` (DVAiryTopClockTails.lean:408) is only e^{−(2/3)x^{3/2}} | PARTIAL: portmanteau through the melon → ALE limit; check that the 2n + m n^{1/3} scaling matches the package rescaling |
| I4 cubic lower tail for A₂(0) | — (package: 3/2 lower tails for the top line, exponential rank tails `detrended_clock_rank_tail` (DVAiryRankRigidity.lean:18)) | **MISSING**. dv21a Thm 3.1 (6) needs GUE = Dyson BM at time 1, the Dumitriu–Edelman tridiagonal model, Ledoux–Rider Lemma 5, Courant–Fischer for λ_k and χ concentration |
| Karlin–McGregor (Lemma 2.5, k ≥ 2) | package Markov/KarlinMcGregorTest, BrownianChamberTransition | not needed for k = 1 |
| Chaining (Lemma 2.3) | `gaussianDyadic_random_modulus`; package KolmogorovChentsov | EXISTS / PARTIAL |
| Measurable conditional quantile Δ_s | Mathlib `condDistrib` + package kernel K | small new |

Carrier caveat: package paths are C(Icc a b, ℝ) and `scaledPathLaw 2`. Host Brownian uses `PathLaw` /
`is_two_sided_wiener₂`. Work in the package carrier and bridge to the host only at the U10 boundary.

## 4. Node list for GRAPH.md (task 4)

Replace the single U7 row by the nodes below. "Lines" means new Lean, low–high.

### 4.1 Common nodes (both variants)

| ID | Statement | Source | Lines | Preds | Existing Lean |
| --- | --- | --- | --- | --- | --- |
| DAU-ALE | U7 interface: A = top line of a package ALE P (hyps as in `melon_limit_topBlock_gibbs`); variance-2 Wiener on C₀([0,ℓ]); frozen statements of U7 (literal) and U7m | dz 738–745; dau 101–109, 186–191 | 0.2–0.5k | — | hyps EXIST |
| DAU-STAT | A(a+·) − A(a) =d A(·) − A(0) − 2a· on C₀([0,ℓ]); sub-window restriction | dau 132–136, (8) 494–500 | 0.2–0.6k | DAU-ALE | `actual_top_rows_time_symmetries` |
| DAU-BG1 | Gibbs for line 1 on [a,b] in the form "conditional law ≤ free bridge / Z", with Z measurable in (A₁(a), A₁(b), A₂\|[a,b]) and Z > 0 a.s. | dau 639–650 | 0.3–0.8k | DAU-ALE | `melon_limit_topBlock_gibbs` |
| DAU-BBM2 | Variance-2 bridge on [−s,s] = law of (pieces on [−s,0], [t,s]) ⊗ independent bridge on [0,t] given (f(0), f(t)) | used in dau 782–840 | 0.8–2k | — | BridgeDisintegration (partial) |
| DAU-L31 | Lemma 3.1 core: E[g(A₁(0),A₁(t),A₂)/Z] = E[X_s·E_{F_s} g(B^s(0),B^s(t),A₂)], X_s = Q_s/Q′_s = 1/E_{F_s}Z(B^s) | dau 763–840 | 1–2.5k | DAU-BG1, DAU-BBM2 | — |
| DAU-L33 | Lemma 3.3: Cameron–Martin ratio for bridges conditioned on NI(g,J) under the shift f^{α,β}, (20)–(21) | dau 858–895 | 1–2.5k | DAU-BBM2 | host Tilt (other carrier) |
| DAU-MCJ | Lemma 2.4, one line: (i) wall on J ⊂ [a,b] (finite union of closed intervals) ≤_st wall on [a,b]; (ii) free ≤_st wall on J; with endpoint monotonicity | dau 652–661; CH14 L2.6–2.7 | 0.8–2k | — | full-interval couplings EXIST (BrownianAvoidingBridgeMonotone.lean) |
| DAU-TUBE | P(‖BB − chord‖_∞ < ½) ≥ p_t > 0 (variance 2) | dau 930–934 | 0.1–0.4k | — | `ch_bridge_chord_tube_uniform_lower` |
| DAU-TL | Package tail wrappers: D = √t + osc_{[0,t]}A₂ has a Gaussian tail; top-line increments for all durations; 3/2 one-point tails of A₁ | dau 1073–1091 (replaced) | 0.6–1.5k | DAU-ALE | `dv_airy_preliminary_modulus`, `dv_airy_top_increment_tail`, `detrended_clock_top_tails` |
| DAU-L32′ | Lemma 3.2 with Δ_s (2.5(b)): X_s ≤ (2/p_t) exp(((1+D)² + 2(1+D)Δ_s)/s); Δ_s is an F_s-measurable quantile with Gaussian tail of proxy O(s) about s² | dau 841–958 (modified) | 1–2.5k | DAU-L31, DAU-L33, DAU-MCJ, DAU-TUBE, DAU-TL | — |

Common subtotal: **6–15k**.

### 4.2 Variant U7m (recommended, needs ruling R-U7)

| ID | Statement | Source | Lines | Preds | Existing |
| --- | --- | --- | --- | --- | --- |
| MIX-C36 | E X_s² < ∞ for s ≥ s₀(t) | dau 1092–1145 (simplified) | 0.4–1k | DAU-L32′ | — |
| MIX-M | m(B) := E[Z⁻¹; Δ ∈ B] is finite and has tails ≤ C e^{−cu^{3/2}} | 2.6 N4, N7 | 0.6–1.5k | DAU-L31, MIX-C36, DAU-MCJ, DAU-TL | — |
| MIX-PFX | Prefix of a bridge 0→δ on [0,t], restricted to [0,ℓ], has density ≤ √(t/(t−ℓ)) w.r.t. W + (δ/t)· | 2.6 N2 | 0.3–0.8k | — | `map_prefixPath_brownianBridgeLaw_eq_withDensity_provider` |
| U7m | Theorem 1.4 / 2.6 | this memo | 0.5–1.2k | DAU-BG1, MIX-M, MIX-PFX, DAU-STAT | template `airy_top_rows_centered_segment_ac` |
| U10-Δ | Lemma 4.5′ (pathwise E*, density-hypothesis form); Lemmas 4.2, 4.4 with the mixture | dz 1398–1477, 1295–1390 | +0.5–1.5k (charged to U10) | U7m | — |

**U7m total: 8–20k (likely ~12k incl. the U10 delta).**

### 4.3 Variant U7-lit (literal Dau24 Cor 1.3, k = 1)

| ID | Statement | Source | Lines | Preds | Existing |
| --- | --- | --- | --- | --- | --- |
| LIT-C36q | Cor 3.6 quantitative for all s ≥ 2t: P(X_s ≥ 1/ε) ≤ e^{O(s³)} ε^{d√(s/t)} | dau 1092–1145 | 0.8–2k | DAU-L32′ | — |
| LIT-T18 | Theorem 1.8, k = 1: L exists; Gibbs of L on {1}×[a,b] (and lines ≥ 2); P(C_>) ≥ e^{−O(t³)}; L\|C_> = A | dau 304–322, 1146–1196 | 1.5–3.5k | LIT-C36q, DAU-L31 | — |
| LIT-L21 | P(A₁(0) > m) ≤ c e^{−(4/3)m^{3/2}} | dau 525–562 | 0.5–1.5k | DAU-ALE | `brownian_bulk_upper_tail_three_halves` (finite n) |
| X-CUBIC | P(A₂(0) < −m) ≤ 2e^{−dm³} | dau 564–577; dv21a 566–700 | **8–20k** | — | **MISSING** |
| LIT-L42 | Lemma 4.1 (k=1 domination) + Lemma 4.2 (Hölder via survival function, optimise s) | dau 1420–1606 | 1.5–3k | LIT-C36q, DAU-MCJ, LIT-L21, DAU-STAT | — |
| LIT-C44 | Lemma 4.3 (transfer A→L) + Cor 4.4 (cubic lower tail of min L₂ on [−λ,λ]) | dau 1614–1663 | 1–2.5k | X-CUBIC, LIT-C36q, DAU-TL | — |
| LIT-L45 | Lemma 4.5.1–4.5.3 + appendix (χ² tail, discrete Dirichlet minimiser, Cameron–Martin for concave C¹ h, tube) | dau 1672–1740, 2949–3130 | 3–7k | DAU-TUBE | — |
| LIT-REV | Time reversal for L: L(r)+r² =d L(t−r)+(t−r)² | dau 1797–1803 | 0.5–1.5k | LIT-T18, DAU-STAT | A-level EXISTS |
| LIT-P46 | Prop 4.6 / Lemma 4.7, k = ℓ = 1 (bins, event E, (48)–(52), error bookkeeping) | dau 1741–2039 | 3–7k | LIT-L42, LIT-C44, LIT-L45, LIT-T18, DAU-MCJ, LIT-REV | — |
| LIT-L51 | Lemma 5.1 (1)–(2) for k = 1 | dau 2074–2245 | 2–4k | LIT-P46, LIT-C44, LIT-T18 | — |
| U7 | Cor 5.2 (upper bound) and Cor 1.3, k = 1 → DZ Lemma 2.8 for every window | dau 2246–2282, 2696–2701; dz 738–741 | 1–2.5k | LIT-L51, DAU-STAT | — |
| U10-Δ′ | Lemma 4.5′ restatement (still needed, see 1.5) | dz 1381–1398 | +0.3–0.8k | U7 | — |

**U7-lit total: 29–70k (likely ~42k), of which X-CUBIC is 8–20k.** The current GRAPH estimate of 20–45k
does not include X-CUBIC.

Not recommended: **CHH23** (94 pp in v1, jump ensemble, more machinery than Dau24): > 60k.

### 4.4 Riskiest steps

1. **X-CUBIC (literal only).** There is no cubic lower tail anywhere in the package. dv21a's proof
   (dv21a 640–700) needs:
   - GUE eigenvalues = Dyson BM at time 1 = the package melon at time 1;
   - the Dumitriu–Edelman tridiagonalisation (a Jacobian theorem);
   - Ledoux–Rider's operator comparison;
   - min-max for λ_k.

   Any of these could balloon. The Airy-kernel alternative (−log det(I − K_Ai) ≳ m³) is worse.
2. **LIT-P46 / LIT-L51 bookkeeping (literal only).**
   - dau compresses errors as "fold into E(a,m,t)", and the formula for E (dau 1753–1757) is garbled in the
     text dump; it must be re-read from the PDF.
   - The step from (57) to Cor 5.2 for x ≪ 0 needs care: e^{f(t)²/4t} against Lemma 5.1(1)'s
     e^{−d|x−Tf(0)|³} on the band |x − Tf(0)| ∈ [S^{1/3}, S^{4/9}]. This is plausible but not displayed.
3. **Ruling R-U7 (U7m).** U7m replaces "bounded density w.r.t. BM" by "bounded density w.r.t. an
   exponentially-tailed drift mixture of BMs". DZ §4 must consume the weaker form (1.4). The change is
   local and checkable (four uses, one restated lemma), but it is a non-literal adaptation.
4. **DAU-L31 measure theory.** Conditional laws on path spaces, two Gibbs windows ([0,t] and [−s,s]), and the
   two-time bridge split. Mitigation: the package kernel K and BridgeDisintegration.
5. **DAU-MCJ.** Moving from the package's full-interval or [0,1] ∪ [T−1,T]-strip couplings to general J needs
   wall approximation with total-variation convergence (Q′_s > 0 a.s. makes the conditioning
   non-degenerate). Low–moderate risk.
6. **Normalisations.**
   - Variance 2 in U7's statement.
   - CHH's L = 2^{−1/2}A − x² differs if anyone switches to CHH.
   - The 4/3 constant for LIT-L21 depends on the package's melon scaling matching 2n + m n^{1/3}.

### 4.5 First packets (can start now; all common to both variants)

All owned directories are under `identification/KPZIdentification/Dau24/`.

| Packet | Owned dir | Nodes | Inputs | Deliverables | Size |
| --- | --- | --- | --- | --- | --- |
| PD1 Bridge toolkit | `Bridge/` | DAU-BBM2, DAU-L33, MIX-PFX, DAU-TUBE (variance-2 wrapper) | package BridgeDisintegration, `brownianBridgeLaw`, tube lemmas; host Tilt as a reference | two-time bridge split; Cameron–Martin ratio (20)–(21) on NI(g,J) sets; prefix-versus-drifted-BM bound; tube ≥ p_t. No Airy objects | 2.5–6k |
| PD2 Sub-window coupling | `Coupling/` | DAU-MCJ | `brownian_avoiding_bridge_ordered_coupling[_no_wall[_to_wall]]`, `exists_closed_coupling_of_marginal_tendsto` | for one bridge: wall on J ≤_st wall on [a,b], and free ≤_st wall on J, for J a finite union of closed intervals and a continuous wall with strict endpoint clearance | 0.8–2k |
| PD3 Interface + statements + tails | `Interface/`, `Tails/` | DAU-ALE, DAU-STAT, DAU-BG1, DAU-TL; frozen-candidate statements of U7 and U7m; Lemma 4.5′ statement for U10 | `melon_limit_topBlock_gibbs`, `actual_top_rows_time_symmetries`, `dv_airy_preliminary_modulus`, `dv_airy_top_increment_tail`, `detrended_clock_top_tails` | exact Lean statements (variance 2, windows, drift shift −2a); the Gibbs "≤ free/Z" form; Gaussian tail of D on [0,t]; tails for Δ_s; one-point tails; normalisation check of the melon scaling against `brownian_bulk_upper_tail_three_halves` | 1.5–3.5k |

Next:
- After PD1–PD3, PD4 = DAU-L31 + DAU-L32′ (common).
- If R-U7 approves U7m: PD5 = MIX-C36, MIX-M, U7m assembly, about 2–4k. U7 then closes in an estimated 8–20k,
  and U10 can be built `_of_inputs` from day one against the U7m statement.
- If the literal route is required: open a spike on X-CUBIC **before** committing (choose tridiagonal versus
  Fredholm, size the GUE ↔ melon link), then LIT-L45 (self-contained real analysis), then LIT-T18 / LIT-P46.

## 5. Suggested GRAPH.md / SCOPE.md edits

- Replace the U7 row by §4.1 + §4.2 (and §4.3 as the alternative). Revise U7 to "8–20k (U7m) / 29–70k
  (literal)".
- Add external input **X-CUBIC**: cubic lower tail of the second Airy line, needed only by the literal route.
  Mark X-DAU's input list as "sharp 4/3 upper tail + cubic lower tail (line 2) + Gibbs".
- §8 flag 1 (dz 745–748): change to "CHH23's L^{∞−} suffices (absorbing the η-loss in Lemma 4.2 into δ).
  Lemma 4.4 → 4.5 needs a restated Lemma 4.5′ in every variant. A drift-mixture comparison (U7m) also
  suffices." Withdraw "Plan on L^∞".
- SCOPE §2 risk 3: same correction. Add ruling R-U7 next to the U6 ruling.
- U10 preds: add U10-Δ (Lemma 4.5′) and DAU-STAT. The window lengths are up to 2θ^{−2/3}.
