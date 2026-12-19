# DZ Theorem 2.9 by a Brownian adaptation of BSS24: deviation memo (2026-12-19)

Companion to GRAPH.md and SCOPE.md (same directory). Desk study, read-only. Nothing was built.

This memo records the deviation the author approved on 2026-12-19 (ledger `lean/ledger/DECISIONS.md`, commit
c972390 in KPZ-directed-landscape-ak4: "documented Brownian adaptation of BSS24"). Each step of BSS24's proof is
matched to its Brownian replacement with a citation. Where no citation exists, a proof sketch is given and the step is
flagged.

## 0. Verdict (read this first)

1. **DZ use much less than BSS24 Thm 2.1.** They use the invariance of a fixed finite k-tuple at a fixed time. They do
   not use the uniqueness clause of their own Thm 2.9, the SH as a process in ξ, or the attractiveness. They also use two
   facts about the k-tuple's law: each Rᵢ is a Brownian motion with slope aᵢ, and each pair (Rᵢ,Rⱼ) has the 2-type
   law.
2. **The Brownian prelimit is exact, not a limit.** In BSS24 the hardest outside input to the invariance proof is
   Busani's theorem: the scaled exponential queue tuple converges to the SH (BSS (3.5), via Thm C.8 + Thm D.4). In the
   Brownian setting this step disappears. The scaled k-type Brownian queue tuple equals DZ's R in law for every N,
   by Brownian scaling and two equivariances of the queue map: a common linear drift, and a time change. If R is built
   first and the prelimit data is obtained from it by inverse scaling, the two are equal pathwise. No convergence
   theorem, no Busemann functions, and no Skorokhod representation are needed.
3. **The multiclass Brownian Burke property is in a published paper with an elementary proof.** It is
   Seppäläinen–Sorensen, Prob. Math. Phys. 4 (2023) (arXiv:2112.10729v5, "SS23b"), Thm 7.11. It is proved from one
   deterministic queue identity (Lemma 7.6 / Thm 7.7) and the two-sided O'Connell–Yor Burke theorem (Thm C.2 =
   [OY01, Thm 4]). The DOV package already proves that Burke theorem as `positive_root_output_brownian_pair`.
   - dv24 (Cor 4.14/4.15) states the same fact in DZ's own LPP notation. It is a preprint, and its proof goes through
     the biHecke-monoid machinery (Prop 4.10).
   - **Recommendation:** cite SS23b as the primary source and dv24 Cor 4.15 as a cross-check.
   - This differs slightly from the ruling's wording ("Dauvergne–Virág 2024's multiclass Brownian Burke"). The content
     is the same; flagged for the author (§5, item D1).
4. **Only DOV Thm 1.3 is needed for the limit step, not DOV Thm 1.5/11.1 (M5/PK3).**
   - BSS's limit step (Lemma 3.2) needs LPP → landscape at one fixed time window, with start and end rows fixed. That
     is the Airy-sheet coupling of DOV Thm 1.3. The package already has it, sorry-free, as
     `airySheet_exists_unique_and_coupling`, with exponential-moment error control on compacts.
   - The general slab L_{s,t} comes from clause 1 of `IsContinuumLandscapeLaw`: slab law = scaled Airy sheet.
   - **So U6 does not depend on M5/PK3.** GRAPH.md's U6 row ("Preds: U5, M5 (blpp)") and SCOPE §2.2 should be
     corrected.
5. **Exactly one step is not in the literature in usable form: exit-point tightness for BLPP** (BSS Lemma C.5 analogue,
   node SH11).
   - BSS's version rests on exponential-model exit-time bounds ([EJS20] via Lemma C.4). I found no Brownian statement
     in the four supplied papers.
   - The replacement is a direct estimate built from bounds already in the package:
     - DOV Prop 2.7 = `brownian_time_barrier_simultaneous`;
     - DOV Thm 2.5 = `brownian_bulk_general_one_point_tail`;
     - `lastPassage_quadrangle`;
     - Brownian growth bounds.
   - A complete sketch is in §3.3. Difficulty is moderate (real-analysis bookkeeping over three regimes). Mathematical
     risk is low.
6. **Size.** About 21k new Lean lines (range 14–34k), with no M5 dependence. This also absorbs GRAPH's U6p (pair
   projection) and the marginal fact. The literal BSS24 route (U6-lit) was 80–180k. SCOPE's total for strategy A is
   unchanged within its error bars.

## 1. DZ Theorem 2.9: exact statement and exact use

Source: Dauvergne–Zhang arXiv:2412.13032v3 = `scratchpad/scope-dz/dl/dz.txt`.

### 1.1 Statement (dz.txt 749–780, §2.3, pp. 15–16)

- **Definition (dz 757–766).** For f = (f₁,…,f_k) : ℝ → ℝᵏ and π = (π₁ ≥ ⋯ ≥ π_k):
  - |π|_f = f_k(π_k) + Σ_{j=1}^{k−1} [f_j(π_j) − f_j(π_{j+1})];
  - f[k → x] = sup over π ∈ ℝᵏ_≥ with π₁ = x of |π|_f.
- **The tuple R (16).** Let a₁ < ⋯ < a_k. Let B = (B_i) be independent two-sided Brownian motions, Bᵢ with slope aᵢ.
  DZ's convention (dz 712–714) is diffusion coefficient 2, i.e. variance 2t. Set
  Rᵢ(x) = R̃ᵢ(x) − R̃ᵢ(0), with R̃ᵢ(x) = B[i → x].
- **Theorem 2.9 ("contained in [BSS24, Theorem 2.1]").** For any a₁ < ⋯ < a_k, if R is independent of the directed
  landscape, then for any s < t,
  (R₁,…,R_k) =ᵈ (R₁◇L_{s,t}, …, R_k◇L_{s,t}) − (R₁◇L_{s,t}(0), …, R_k◇L_{s,t}(0)).
  "Moreover, (R₁,…,R_k) is the unique (in law) k-tuple satisfying the stationarity property above and the asymptotic
  slope condition lim_{t→±∞} Rᵢ(t)/t = aᵢ."
- Here (f◇L_{s,t})(y) = sup_x f(x) + L(x,s;y,t).
- The k = 2 case is "Property ∗" (dz 466–480, Remark 1.9, p. 10).

### 1.2 Every use in DZ (exhaustive grep of "Theorem 2.9", "Property ∗", "slope", "unique")

| dz lines | Where | What is used |
| --- | --- | --- |
| 943–944 | Prop 3.8 setup | R is DZ's (16) tuple with any slopes (e.g. aᵢ = i). Definition only. |
| 994 | Lemma 3.10 proof | \|Rᵢ(x) − Rᵢ(0) − aᵢx\| < \|x\| + M with probability 1 − Ce^{−cM}. Needs only that **Rᵢ's marginal is a BM with slope aᵢ.** |
| 1060 | before Lemma 3.12 | Prop 3.11 "relies on … the joint law of Rᵢ and Rⱼ, together with Property ∗". |
| 1086–1090 | Lemma 3.12 proof | "By Theorem 2.9 the law of each Hᵢ [= Rᵢ◇L_{0,s}] is a Brownian motion with drift aᵢ" (up to a constant). Uses **invariance and the single-class marginal.** |
| 1183–1230 | Prop 3.7 proof (§3.4) | R = f(B) with f the map (16), for Cameron–Martin; "Rᵢ is a Brownian motion with drift i ≤ k" (1223). Uses **the definition and the marginal.** |
| 1238 | §4 opening | "Without loss of generality i = 1, j = 2." Needs the **pair-projection property** for k ≥ 3: (Rᵢ,Rⱼ) has the 2-type law with slopes (aᵢ,aⱼ). This is GRAPH's U6p. |
| 1247 | Lemma 4.1 | "H₁ − H₁(0) is a BM with drift 1 (Theorem 2.9)". **Invariance + marginal.** |
| 1260–1266 | §4, before Lemma 4.2 | "By Theorem 2.9, we can couple (H₁,H₂) with (B₁,B₂) so that B₁ = H₁ − H₁(0), B̃₂ − B̃₂(0) = H₂ − H₂(0)." Uses **invariance of the pair + the explicit 2-type law (projection).** |

Consequences for the formal statement:

- **Used:**
  - (U6-inv) invariance of the k-tuple, for every s < t, with R independent of L;
  - (U6-marg) each Rᵢ is a variance-2 BM with slope aᵢ;
  - (U6-pair) for i < j, (Rᵢ,Rⱼ) =ᵈ (B₁′, B₁′(·) + sup_{y≤·}(B₂′−B₁′)(y) − sup_{y≤0}(B₂′−B₁′)(y)), with B₁′, B₂′
    independent variance-2 BMs of slopes aᵢ, aⱼ.
  - Pair invariance follows from k-tuple invariance by projection.
- **Not used:** the uniqueness ("Moreover …") clause. It is never invoked in dz §3–§4 (grep for "unique" at dz
  1081, 1206 shows only unrelated uses).
  - Recommendation: the frozen U6 statement should be the invariance only, with U6-marg and U6-pair as separate
    nodes.
  - Formalizing the uniqueness clause would add the BSS attractiveness argument, ≈4–10k (§2.2, §4 SH16).
  - **Needs an author decision on statement fidelity** (§5, item D2).
- DZ's "contained in [BSS24, Thm 2.1]" requires identifying (16) with BSS's Φᵏ (Def D.1). GRAPH §8 flagged this as
  depending on dv24. The adaptation proves DZ's (16) form directly, so the identification is not needed. Remark: it is
  in any case elementary — SS23b Lemma 7.1, Lemmas 9.2–9.4 and Thm 5.4 (first part) give (16) ↔ Φᵏ up to the
  reflection f ↦ −f(−·).

## 2. BSS24's proof, reconstructed

Source: Busani–Seppäläinen–Sorensen, Ann. Probab. 52(1) (2024) 1–66; arXiv:2203.13242v8 =
`ak4graph/papers/2203.13242.txt`. Theorem 2.1 is at bss 403–428 (pp. 7–8). The proof is §3, bss 537–745 (pp. 10–13).

The SH normalization there: G_ξ is a BM with variance 2 and drift 2ξ. So DZ's R with slopes aᵢ is BSS's
(G_{a₁/2},…,G_{a_k/2}).

### 2.1 Invariance (bss 577–714)

| Step | bss lines / page | Content | Inputs |
| --- | --- | --- | --- |
| B1 | 577–585, p.11 | Reduce to a fixed finite tuple (G_{ξ₁},…,G_{ξ_k}) and fixed t > 0: goal (3.3). | — |
| B2 | 585–600 | Prelimit stationary data: ρᵢ = ½ − 2^{−4/3}ξᵢN^{−1/3}; (I^{N,1..k}) ∼ µ^{ρ} (C.12), the multiclass exponential queue measure (iterated D-maps applied to independent i.i.d. Exp(ρᵢ) sequences). F_i^N = partial sums; G_i^N scaled by (3.4). | Def (C.12) (bss 3801–3819), from FS20 (3-3). |
| B3 | 601–606 | **(3.5): (G^N_i)ᵢ ⇒ (G_{ξᵢ})ᵢ in C(ℝ,ℝᵏ).** | Thm C.8 = [FS20 Thm 3.2] (exponential Busemann functions ∼ µ^ρ), bss 3827; Thm D.4 = [Bus21] main theorem (scaled exponential Busemann process → SH), bss 3906. |
| B4 | 607–622 | LPP with initial data F_i^N on line 0, exponential bulk weights, (C.3); scaled H^N_{i,t} (3.6). | Def (C.3), bss 3529. |
| B5 | 623–633 | **Exact stationarity:** (H^N_{i,t} − H^N_{i,t}(0))ᵢ =ᵈ (G^N_i)ᵢ for tN ∈ ℤ. | Lemma C.2 (LPP with boundary = iterated queue map D; dynamic programming), bss 3572, p.58–59. Thm C.7 = [FS20 Thm 5.4] (µ^ρ invariant under one multiclass queue step with Exp(1) service), bss 3821, p.62. Lemma C.1 = [FS20 Lemma B.2] (one-class Burke). |
| B6 | 635–660 (Lemma 3.2) | Rewrite H^N_{i,t}(y) = sup_x G^N_i(x) + L_N(x,0;y,t) ((3.8)–(3.9)), L_N the scaled exponential LPP. | Algebra. |
| B7 | 661–670 | Exit points Z^N_i(y) (largest maximizer, (C.4)) are nondecreasing in y. If \|Z\| ≤ M·2^{5/3}N^{2/3} at both ends a, b, the sup localizes to [−M,M]. | Planarity (implicit). |
| B8 | 670–675 | Skorokhod coupling of (G^N, L_N) → (G, L) a.s., uniformly on compacts. | (3.5), Thm C.6 = [DV21b Thm 1.7] (exponential LPP → DL coupling), bss 3754, p.61–62; independence. |
| B9 | 676–712 | Error split (3.10)–(3.13). (3.10) → 0 by the coupling; (3.11)–(3.12) → 0 as M → ∞ by Lemma B.2 + BM growth; (3.13) → 0 by Lemma C.5. | Lemma B.2 = [DOV Cor 10.7] (DL global parabolic bound), bss 3035, p.50. Lemma C.5 (exit-point tightness), bss 3706, p.60–61, proved from Lemma C.3 (quadrant/half-plane stationary coupling, bss 3627) and Lemma C.4 = [EJS20 Thm 2.5] (exponential exit-time tails, bss 3692). |
| B10 | 712–714 | (3.7) holds, hence (3.3): the limits of identically distributed sequences agree. | — |

Remark: BSS state invariance in D(ℝ, C(ℝ)), as a process in ξ. They reduce it to B1 by finite-dimensional marginals,
which also needs the SH path-space construction ([Bus21], [SS23b]). DZ never need the process level.

### 2.2 Attractiveness / uniqueness (bss 715–745). Not needed by DZ.

| Step | Content | Inputs |
| --- | --- | --- |
| A1 | For ε > 0 pick δ with P(G_{ξᵢ±δ} = G_{ξᵢ} on [−a,a] ∀i) ≥ 1 − ε/2. | Thm D.5(vi) ([Bus21 Thm 1.2], [SS23b Thm 3.15/7.20]): local constancy of the SH in ξ. |
| A2 | Invariance applied to the (ξ±δ) tuples gives (3.14). | §2.1 |
| A3 | For large t, exit points are ordered: Z_{G_{ξ−δ}} ≤ Z_h ≤ Z_{G_{ξ+δ}} ((3.15)). | Lemma B.1 (DL reflection), Lemma B.6 (drift conditions (2.4) force exit-point ordering; bss 3137). |
| A4 | Ordered exit points sandwich increments ((3.16)); conclude. | Lemma B.5(iii) (bss 3119). |
| L3.1 | Markov property on the state space Y (bss 549–575). | Lemmas B.5, B.8, B.9. Used only for Remark 2.3. |

## 3. Brownian replacements

Notation for the Brownian side:

- **Lean variant of B2/B3/SH8.** The code rescales the rows to variance 2 and drift −2s² instead of rescaling R to variance 1 (`StationaryHorizon/Limit/PrelimitLaw.lean`); the two are equivalent.
- **BLPP environment.** The package's rows `w.2 n i` (N = n+1 rows) are i.i.d. standard (variance 1) two-sided BMs.
  `lastPassage f ⟨(s,t),_⟩` is the LPP from row N at time s to row 1 at time t.
- **Package coupling identity (DOV Thm 1.3).** For physical start P_N(x) = 2xN^{−1/3} and end
  T_N(y) = 1 + 2yN^{−1/3}:
  lastPassage(P_N(x) → T_N(y)) = 2√N + 2(y−x)N^{1/6} + N^{−1/6}(S + o_N)(x,y).
  Here S has the Airy sheet law σ, and sup_K \|o_N\| → 0 with exponential moments (`airySheetCouplingIdentity`,
  `AirySheetErrorsAsymptoticallySmall`).
- **One-row queue step**, DZ (past-sup) convention: Q_W(h)(x) = sup_{z≤x} [h(z) + W(x) − W(z)]. This equals SS23b's
  D(Z,B) after the reflection f̃(t) = −f(−t) (SS23b Lemma 9.4, line 4883, p.72), with Z = h̃ (arrivals) and B = W̃
  (service).

### 3.1 Step-by-step table

| BSS step | Brownian replacement | Citation (paper, result, line/page) | In literature? |
| --- | --- | --- | --- |
| B1 | Same: fixed k, fixed s < t. DZ need only this. | dz 768–772 | n/a |
| B2 | Prelimit data f^N = DZ's (16) applied to independent **variance-1** BMs W^{(i)} with drifts μᵢ^N = √N + aᵢN^{1/6}/2 (positive, increasing for N ≥ N₀(a)). This is the k-type Brownian queue measure µ^λ of SS23b Def 3.5, reflected. | SS23b Def 3.5 (line 708, p.13), maps (3.7)–(3.11) (lines 655–695, p.12); closed form = DZ (16) by SS23b Lemma 7.1 (line 1980, p.32–33) + reflection (Lemma 9.4). dv24 states the same object as an LPP from −∞ (dv24 Cor 4.15, line 1791). | YES |
| B3 | **Replaced by an exact identity (no limit).** G^N_i(x) := N^{1/6}(f_i^N(2xN^{−1/3}) − f_i^N(0) − 2xN^{1/6}) satisfies (G^N_i)ᵢ =ᵈ (Rᵢ)ᵢ (DZ's R, variance 2, slopes aᵢ) for every N ≥ N₀. Conversely, define W^{(i)} from DZ's B by the inverse map; then G^N = R pathwise. Proof: (16) commutes with adding a common linear function to all inputs (\|π\|_{f+ℓ} = \|π\|_f + ℓ(π₁)), with affine time changes, and with positive multiples. Brownian scaling then maps variance-1, drift-μᵢ inputs to variance-2, slope-aᵢ inputs: N^{1/6}W(2xN^{−1/3}) has variance 2x, and the drift term is 2x(μN^{−1/6} − N^{1/3}) = aᵢx. | SS23b Lemma 3.6(iii) (scaling relations, line 712; proof p.43) and SS23b Remark 5.6 / dv24 Lemma 3.5 (common linear shift). The exact identity of SH finite-dimensional laws with reflected µ^α is SS23b Thm 5.4, first part (line 1860, p.30). SS23b Thm 5.7 (p.31) is the Brownian analogue of Busani's D.4 and is proved by just this scaling plus weak continuity in the drifts (Lemma 3.6(i)). With drifts chosen linear in N^{1/6}, continuity is not needed. | YES (the scaling is a citation; the specific drift parametrization is a 3-line computation) |
| B4 | BLPP with initial data f^N entering at row N: h^N_i(T) = sup_{z≤T} [f_i^N(z) + lastPassage(z → T)]. | DOV §2/§3 LPP; package `lastPassage`, `lastPassage_comp_common_row` (frozen). | YES |
| B5 | **Exact stationarity.** (a) Dynamic programming: h^N = Q_{W_1} ∘ ⋯ ∘ Q_{W_N}(f^N), coordinatewise with the same rows (BSS Lemma C.2 analogue). (b) One-row multiclass invariance: if η ∼ µ^λ (all λᵢ > 0) and W is an independent driftless BM, then (Q_W(ηᵢ) − Q_W(ηᵢ)(0))ᵢ ∼ µ^λ. (c) Iterate N times; each row is independent of everything before it. (d) Shift-stationarity of µ^λ moves the recentering point from 0 to T_N(0) = 1. Conclusion: (H^N_i(y) − H^N_i(0))ᵢ =ᵈ (G^N_i)ᵢ = R, where H^N_i(y) := N^{1/6}(h^N_i(T_N(y)) − 2√N − 2yN^{1/6}). | (a) BSS Lemma C.2 argument verbatim (bss 3572–3617), with the package's `lastPassage_comp_common_row`. (b) **SS23b Thm 7.11** (line 2457, p.39–40), proved from Lemma 7.6 (line 2160, p.35–38, deterministic), Thm 7.7 / (7.12) (line 2374, p.38–39), Thm 7.9 (line 2420, p.39), Thm C.2 = [OY01 Thm 4] (line 5170, p.77). Cross-check: dv24 Thm 4.13 (line 1744, p.35), Cor 4.14 (1783), **Cor 4.15** (1791, p.36), which is (a)–(c) for m = N rows in DZ's notation. (d) SS23b Lemma C.3 (line 5175) + increment-stationarity of BM. | YES (SS23b is published; dv24 is a preprint) |
| B6 | H^N_i(y) = sup_{x ≤ y + N^{1/3}/2} [Rᵢ(x) + (S + o_N)(x,y)] **exactly** on the coupling event: substitute z = P_N(x) into B4, use the coupling identity, and use B3 for the scaled initial data. | Package `airySheetCouplingIdentity` (DOV Thm 1.3, dov 123). | YES (algebra) |
| B7 | The largest maximizer is nondecreasing in y. | DOV Prop 3.8 (quadrangle inequality, dov 928, p.21) = package `lastPassage_quadrangle`, `preliminaryAirySheet_quadrangle` (AirySheetQuadrangleLimit.lean). | YES |
| B8 | **No Skorokhod step.** Put (R, B) independent of the package coupling π (product measure). R is not approximated at all. The only error is o_N, and sup_K \|o_N\| → 0 in probability follows from `AirySheetErrorsAsymptoticallySmall` (∫ a^{‖o_N\|_K‖^{3/2}} → 1 with integrand ≥ 1). Replaces Thm C.6 = DV21b Thm 1.7 (exponential LPP → DL), which is **not needed**. | Package `airySheet_exists_unique_and_coupling` (DOV Thm 1.3). | YES |
| B9 (3.10) | → 0 by the uniform-on-compacts error. | as B8 | YES |
| B9 (3.13) | **Exit-point tightness for BLPP with stationary initial data, uniform in N** (Lemma C.5 analogue). | **No citation found.** Proof sketch in §3.3 from DOV Prop 2.7 ([DV21a Prop 4.3]; package `brownian_time_barrier_simultaneous`), DOV Thm 2.5 (package `brownian_bulk_general_one_point_tail`), Brownian growth bounds, and an exact concavity identity. An alternative route goes through the package's 1-class stationary BLPP (KH `cor:BLPP-Burke` = `blpp_burke_of_deps`, "wrong exit" bounds in `BrownianConcreteShortExit.lean`), mimicking Lemma C.3 + C.4. Not recommended: more glue. | **NO, flagged** |
| B9 (3.11)–(3.12) | Limit-side localization: P(sup over \|x\|>M of Rᵢ(x) + S(x,y) ≥ Rᵢ(0) + S(0,y)) → 0 as M → ∞. Two routes: (i) pass the uniform-in-N bound of SH11 to the limit on [M, M′] and let M′ ↑ ∞; or (ii) BSS's route, Lemma B.2 = DOV Cor 10.7 for the sheet + BM growth. Route (i) needs nothing new. | (i) §3.3. (ii) package `continuum_landscape_global_parabolic_bound` (abstract; needs tail inputs — GRAPH U4). | YES (i is a corollary of SH11) |
| B10 | The equal laws for each N and convergence in probability on compacts give (Rᵢ◇S − (Rᵢ◇S)(0))ᵢ =ᵈ R. For general s < t: clause 1 of `IsContinuumLandscapeLaw` gives L_{s,t} =ᵈ scaled sheet with d = t − s. Then (R◇scale_d S)(y) = d^{1/3}(R′◇S)(d^{−2/3}y), where R′(u) = d^{−1/3}R(d^{2/3}u) is DZ's tuple with slopes aᵢd^{1/3} (same scaling lemma as B3). | Package `IsContinuumLandscapeLaw` clause 1 (ContinuumLandscapeLawInterface.lean:31). | YES |
| U6-marg | Each Rᵢ is a variance-2 BM with slope aᵢ: Rᵢ = Q_{B₁}(Q_{B₂}(⋯(Bᵢ))) up to recentering, and iterated one-class Burke applies (each output depends only on later lines). | SS23b Thm C.2 = [OY01 Thm 4]; also SS23b Lemma 3.6(ii) (single index). | YES |
| U6-pair | (Rᵢ,Rⱼ) =ᵈ 2-type law with slopes (aᵢ,aⱼ): the projection/consistency of µ^λ. | **SS23b Lemma 3.6(ii)** (statement line 712, proof lines 2580–2650, p.41–43). Proof: identity (7.12) + Thm 7.9, i.e. the same two ingredients as B5(b). | YES |
| A1–A4 (uniqueness) | Not needed. If required: A1 for finite tuples follows from the 2-type law (P(G_{ξ+δ} = G_ξ on [−a,a]) → 1 as δ → 0, since sup_{y≤−a}(B₂−B₁) has drift 2δ → 0 and is attained further and further left). A3/A4 need DL exit-point comparisons (BSS Lemmas B.5, B.6). | BSS 715–745; [SS23b Thm 3.15] | partially; not recommended |

### 3.2 Why this is shorter than BSS's exponential route

- **Gone:**
  - exponential Busemann functions (Thm C.8 / FS20 Thm 3.2);
  - Busani's convergence theorem (D.4) and the SH path-space construction;
  - exponential LPP → DL (Thm C.6 = DV21b Thm 1.7, which needs the Dauvergne–Nica–Virág RSK / uniform Airy-line-ensemble
    convergence: a second DOV-sized development);
  - EJS20 exit bounds (Lemma C.4);
  - the quadrant coupling (Lemma C.3);
  - Skorokhod representation.
- **Kept, in Brownian form:**
  - the queue algebra and multiclass Burke (SS23b §7, about 10 pages, elementary);
  - the LPP-with-boundary dynamic programming;
  - the limit lemma (Lemma 3.2), using the package's DOV Thm 1.3 coupling;
  - one exit-point estimate.
- **dv24 is not needed at all.** It remains a cross-check: Cor 4.15 is literally the finite-N statement B5 in DZ's
  notation.

### 3.3 Proof sketch for the uncited step SH11 (exit-point tightness), and its risk

**Claim.** For each class i, each y in a compact K, and each ε > 0, there are M and N₀ such that for all N ≥ N₀:

P( ∃ x with \|x\| > M and x ≤ y + N^{1/3}/2 : Rᵢ(x) + S_N(x,y) ≥ Rᵢ(0) + S_N(0,y) − 1 ) ≤ ε,

where S_N := S + o_N is the preliminary sheet.

- The margin "−1" makes the statement pass to the limit in SH12.
- Uniformity over y ∈ K follows from the two endpoints of K by B7 (quadrangle). If the maximizers at both endpoints lie
  in [−M, M], every maximizer in between does.

**Physical units.** Drop i. Let f = f^N: marginally a variance-1 BM with drift μ = √N(1 + (a/2)N^{−1/3}) (U6-marg).
Let T = T_N(y), u = T − z ≥ 0, and Φ(z) = f(z) + LPP(z → T). Write κ = μ/√N and u* = κ^{−2} = 1 − aN^{−1/3} + O(N^{−2/3}).

1. **Deterministic part, exact identity.** With ψ(z) = μz + 2√(N(T−z)):
   ψ(z*) − ψ(z) = √N (√u − √u*)² / √u*.
   (From κu − 2√u + κ^{−1} = (√u − √u*)²/√u*.) In scaled units, u − u* ≈ −2(x − x*)N^{−1/3} with x* = y + a/2 + O(N^{−1/3}).
   So the penalty is ≈ (x − x*)² N^{−1/6} near u*, ≥ c√N·u for u ≥ 3/2, and ≥ c√N for u ≤ 1/2.
2. **LPP upper bound, all spans simultaneously.** With probability ≥ 1 − Ae^{−cm^{3/2}}, for all u ≥ 0:
   LPP(T−u → T) ≤ 2√(Nu) + √u N^{−1/6}[m + B log^{2/3}(1 + N^{1/3}\|log u\|)].
   Source: DOV Prop 2.7 = package `brownian_time_barrier_simultaneous` (stated for LPP from (0, top row) to
   (t, bottom row) on one-sided rows). It transfers to u ↦ LPP(T−u → T) by Brownian time reversal at T together with
   reversing the row order. That transfer is the only glue.
3. **LPP lower bound at x = 0.** LPP(0 → T) ≥ 2√(NT) − m√T·N^{−1/6} with probability ≥ 1 − Ae^{−cm^{3/2}}.
   Source: DOV Thm 2.5 = `brownian_bulk_general_one_point_tail` + Brownian scaling.
4. **Brownian part of f.** \|W_f(z) − W_f(0)\| ≤ m(1 + \|z\|^{1/2} log(2 + \|z\|)) for all z, with probability
   ≥ 1 − Ce^{−cm} (dyadic blocks + reflection principle).
5. **Combine.** Subtract Φ(0) from Φ(z), multiply by N^{1/6}, and use ψ(0) ≥ ψ(z*) − C (x* = O(1) in scaled units).
   The scaled advantage of z over 0 is at most:
   - **Region \|u − u*\| ≤ 1/2:**
     −c(x − x*)² + C + m + B log^{2/3}(C\|x\| + 2) + m√(2\|x\|) log(2+\|x\|) (here \|log u\| ≤ C\|u − 1\|);
   - **Region u ≥ 3/2:**
     −cN^{2/3}u + √u[m + B log^{2/3}(1 + N^{1/3} log u)] + N^{1/6} m √u log(2+u);
   - **Region u ≤ 1/2:**
     −cN^{2/3} + C(m + log N) + N^{1/6}·O(m).

   For N ≥ N₀(m) the last two regions are negative. In the first region the expression is < −1 once \|x\| ≥ M(m).
   Taking m large makes the exceptional probabilities ≤ ε.

**Assessment.**

- Risk is low: every probabilistic ingredient is proved in the package, and the rest is calculus with explicit
  constants.
- The glue items:
  - the time/row reversal of the package's one-sided-row bound;
  - the variance-1 versus variance-2 conventions;
  - the guard x ≤ y + N^{1/3}/2;
  - measurability of the sup over x (a countable dense sup, by continuity).
- Lean size 2–5k. This is the largest new probabilistic node.

### 3.4 Risk register for the adaptation

| # | Risk | Assessment |
| --- | --- | --- |
| R1 | SS23b Lemma 7.6 is a 1.5-page case analysis on half-line sups (attained maxima, IVT) and must be restated in the past-sup convention. | Published and checked; elementary. Low–moderate Lean friction (2–4k). Alternative: formalize directly in SS's future convention and reflect once at the end (SH1). |
| R2 | Convention glue: past/future sups (reflection), variance 1 (BLPP, package Burke) vs 2 (DZ), the drift sign of the "service" line, recentering constants. | Low mathematical risk, real Lean cost. Do an early one-class sanity check: Q_W(h) for drift-μ h is a drift-μ BM, matched against `positive_drift_future_output_law`. |
| R3 | Exit-point tightness (SH11) is new. | Sketch above. Low–moderate. |
| R4 | dv24 is a preprint. | Not on the critical path (SS23b is published). Low. |
| R5 | Uniqueness clause of DZ Thm 2.9 not proved. | DZ never use it (§1.2). Needs author sign-off on the U6 statement (§5, D2). |
| R6 | The DZ map (16) is a sup that can be +∞ off a null set; Rᵢ must be continuous to live in C(ℝ). | Junk-value definition plus an a.s. finiteness/continuity lemma (SH0). Low. |
| R7 | DOV Thm 1.3's coupling in the package fixes one law σ, while DZ's L is "a" DL law P. | Both have slab law = scaled σ by clause 1, and σ is unique (`IsAirySheet` uniqueness). Low. |

## 4. Node list for GRAPH.md

Notes on the table below:

- Status uses GRAPH's vocabulary: EXISTS, PARTIAL, MISSING.
- "Lines" = new Lean, low–high.
- Owned directory suggestion: `identification/KPZIdentification/StationaryHorizon/`.
- All package names are in contrib/DirectedLandscapeDOV/PathLaws, namespace `PathLaws.DL` unless noted.

| ID | Statement | Source | Status / existing pieces | Lines | Preds |
| --- | --- | --- | --- | --- | --- |
| SH0 | Definitions: DZ's f[i→x] (dz 757–762) with junk value off the finite set; `dzHorizon B : Fin k → C(ℝ,ℝ)`; input law = product of variance-2 two-sided BMs with slopes a (StrictMono a); sup-convolution `h ◇ S` and its recentering. Measurability. A.s. finiteness, continuity, and attainment of the sup under the input law. | dz 757–766; SS23b (3.5)–(3.11), Lemma 3.4, Lemmas 7.1–7.4 | PARTIAL: `is_two_sided_brownian_with_drift`, `IsTwoSidedBrownianReal`, `extendedFuturePitman` (measurable future Pitman map, BBO §5.4), PitmanTwoSidedWorkload | 1.5–3k | — |
| SH1 | Queue algebra: f[i→·] = iterated one-row maps Q (SS23b Lemma 7.1 reflected). Equivariance under a common linear drift, a time shift (SS23b Lemma C.3), affine time change and scaling (deterministic part of SS23b Lemma 3.6(iii)). Q(h + c) = Q(h) + c. | SS23b Lemma 7.1 (p.32), Lemma 9.4 (p.72), Lemma C.3 (p.77); dv24 Lemma 3.5 | MISSING | 1–2.5k | SH0 |
| SH2 | Two-line Brownian Burke (DZ convention): W drift d, h drift μ > d, independent. Then Q_W(h) − Q_W(h)(0) is a drift-μ BM, independent of the dual output (a drift-d BM). | [OY01 Thm 4] = SS23b Thm C.2 (p.77) = dv24 Thm 4.13 (p.35) | PARTIAL: `positive_root_output_brownian_pair`, `positive_drift_future_output_law` (BrownianPositiveRootOutput.lean) — EXISTS in BBO future-Pitman form; needs reflection/variance glue | 0.5–1.5k | SH0, SH1 |
| SH3 | Deterministic intertwining: SS23b Lemma 7.6 and Thm 7.7, in particular (7.12): D^{(n+1)}(Zⁿ,…,Z¹,B¹) = D^{(n)}(D(Zⁿ,Bⁿ),…,D(Z¹,B¹)) with Bʲ = R(Z^{j−1},B^{j−1}), under strict slope hypotheses. | SS23b Lemma 7.6 (lines 2160–2373, p.35–38), Thm 7.7 (2374–2398, p.38–39) | MISSING (the package's `adjacentPitmanUpdate_multipath` / `pitmanWordAction_multipath` are one-sided melon versions: pattern only) | 1.5–4k | SH1 |
| SH4 | Multiline invariance: independent BMs with drifts 0 < λ₁ < ⋯ < λ_k, plus a fresh driftless BM. One multiline step (7.13) returns independent BMs with the same drifts. | SS23b Thm 7.9 (line 2420, p.39) | MISSING | 1–2.5k | SH2 |
| SH5 | **Multiclass Brownian Burke**: µ^λ is invariant under one BLPP row: η ↦ (Q_W(ηᵢ) recentered)ᵢ. | SS23b Thm 7.11 (line 2457, p.39–40); cross-check dv24 Cor 4.14 | MISSING | 0.3–0.8k | SH3, SH4 |
| SH6 | Projection: (a) each Rᵢ is a variance-2 BM with slope aᵢ (**U6-marg**); (b) any subtuple of R has the law of DZ's construction with the corresponding slopes; in particular pairs (**U6-pair**, replaces GRAPH U6p). | SS23b Lemma 3.6(ii) (proof lines 2580–2650, p.41–43); dz 994, 1086, 1223, 1238, 1260 | MISSING | 0.8–2k | SH3, SH4 (SH2 alone suffices for (a)) |
| SH7 | N-row stationarity in BLPP form: h^N(T) = sup_{z≤T} f^N(z) + lastPassage(z→T). (h^N(T+·) − h^N(T))ᵢ =ᵈ (f^N_i(·) − f^N_i(0))ᵢ for every T, with N i.i.d. rows independent of f^N. Includes the dynamic-programming identity (BSS Lemma C.2 analogue) and shift-stationarity of µ^λ. | BSS Lemma C.2 (bss 3572–3617, p.58–59); SS23b Thm 7.11 iterated; dv24 Cor 4.15 (p.36) | PARTIAL: `lastPassage_comp_common_row` (frozen), `lastPassage` | 1.5–3k | SH1, SH5 |
| SH8 | Exact scaling of the prelimit: with μᵢ^N = √N + aᵢN^{1/6}/2, the map x ↦ N^{1/6}(f(2xN^{−1/3}) − f(0) − 2xN^{1/6}) sends the variance-1 / drift-μ^N tuple law to DZ's R law. In the coupling it is the identity on R. | SS23b Lemma 3.6(iii) (p.43), Thm 5.4/5.7 (p.30–31) | PARTIAL: `is_two_sided_brownian_with_drift_rescale_provider` | 0.5–1.2k | SH1, SH0 |
| SH9 | Coupling rewrite (BSS (3.8)–(3.9)): on the product of the package coupling π with independent R, H^N_i(y) = sup_{x ≤ y+N^{1/3}/2} [Rᵢ(x) + (S + o_N)(x,y)] a.s. for all y, and (H^N − H^N(0)) =ᵈ R. | BSS 635–660; DOV Thm 1.3 | PARTIAL: `airySheet_exists_unique_and_coupling`, `airySheetCouplingIdentity`, `preliminaryAirySheet` — EXISTS | 1–2.5k | SH7, SH8 |
| SH10 | The largest maximizer of x ↦ Rᵢ(x) + S_N(x,y) is nondecreasing in y. Localization at the two endpoints of a compact K localizes all y ∈ K. | BSS 661–670; DOV Prop 3.8 (p.21) | PARTIAL: `lastPassage_quadrangle`, `preliminaryAirySheet_quadrangle` — EXISTS | 0.3–0.8k | SH9 |
| SH11 | **Exit-point tightness, uniform in N** (BSS Lemma C.5 analogue), as stated in §3.3, with margin 1. | **No citation.** §3.3 sketch from DOV Prop 2.7, Thm 2.5 | PARTIAL: `brownian_time_barrier_simultaneous` (DOV Prop 2.7), `brownian_bulk_general_one_point_tail` (DOV Thm 2.5) — EXISTS; reversal glue + calculus MISSING | 2–5k | SH6(a), SH9, SH10 |
| SH12 | Limit-side localization (BSS (3.11)–(3.12)) for Rᵢ◇S. | BSS 690–705; obtained from SH11 by a limit | MISSING (corollary) | 0.4–1k | SH11 |
| SH13 | Lemma 3.2 analogue: (H^N_i)ᵢ → (Rᵢ◇S)ᵢ in probability, uniformly on compacts. Maxima are attained. | BSS Lemma 3.2 (bss 635–714, p.11–12) | MISSING | 0.8–1.5k | SH9–SH12, `AirySheetErrorsAsymptoticallySmall` |
| SH14 | Invariance for the Airy sheet: (Rᵢ◇S − (Rᵢ◇S)(0))ᵢ =ᵈ R as random elements of C(ℝ)ᵏ. | BSS 712–714 (B10) | MISSING | 0.4–1k | SH9, SH13 |
| SH15 (= U6) | **DZ Thm 2.9, invariance clause:** for P with `IsDirectedLandscapeLaw P`, every StrictMono a : Fin k → ℝ and every s < t, the law of the recentered (Rᵢ◇L_{s,t})ᵢ under law(R) ⊗ P equals law(R). | dz 768–772; BSS Thm 2.1 (invariance) | MISSING | 0.5–1.2k | SH14, SH1, SH8, package `IsContinuumLandscapeLaw` clause 1 |
| SH16 (optional) | Uniqueness clause of DZ Thm 2.9 (BSS attractiveness A1–A4). **Not used by DZ.** | BSS 715–745; Lemmas B.5, B.6 | MISSING | (4–10k) | SH15, U4 |

### 4.1 Edges into existing GRAPH nodes

- **U6 := SH15.** Remove M5 from U6's predecessors. U5 is not needed either: real 1:2:3 scaling enters only through
  clause 1 of the slab law.
- **U6p := SH6(b).** Delete GRAPH's separate U6p row and its 1–4k.
- **New node U6m := SH6(a)** (marginal). Used by U9 (Lemma 3.12, dz 1086), U10 (Lemma 4.1, dz 1247), U11 (dz 1223)
  and Lemma 3.10 (dz 994, inside U8).
- U9 → {SH15, SH6(a)}; U10 → {SH15, SH6(a), SH6(b)}; U11 → {SH0, SH6(a)}; U8 → {SH0, SH6(a)}.
- External-input table, GRAPH §7:
  - **X-BSS** becomes "SS23b Thm 7.11, Lemma 3.6(ii)(iii), Lemma 7.6/Thm 7.7/Thm 7.9 (published) + [OY01 Thm 4]
    (package) + DOV Thm 1.3 (package) + DOV Prop 2.7, Thm 2.5 (package)".
  - **X-SHP** becomes "SS23b Lemma 3.6(ii)".
- **GRAPH §8, last bullet** (identification with dv24's LPP description) is discharged: SH15 is stated for DZ's (16)
  object.

### 4.2 Total

| | Low | Likely | High |
| --- | ---: | ---: | ---: |
| SH0–SH15 (U6 + U6m + U6p) | 14k | 21k | 34k |
| SH16 (uniqueness clause; not recommended) | +4k | +6k | +10k |

Comparison with SCOPE.md:

- SCOPE had "U6-blpp 12–30k (+M5 shared)" and "U6p 1–4k", i.e. 13–34k plus a dependence on PK3.
- The new block is 14–34k (likely ≈21k) with **no** PK3/M5 dependence. The strategy-A total (~140k likely) is
  unchanged within its error bars.
- The schedule gains: U6 can start immediately in parallel. Every predecessor is either in the package or new
  elementary queue algebra.

Suggested packet:

- **PK9 "Stationary horizon (Brownian)"**, owned dir `StationaryHorizon/`.
  - Phase a: SH0–SH6 — queue algebra and Burke; no landscape.
  - Phase b: SH7–SH15 — landscape limit; needs only package imports.
- First milestone: SH2 glue + SH5 for k = 2. This retires risk R2 early.
- Spike: SH11 calculus at fixed N in the three regimes, before committing.

## 5. Items for the author's record (the deviation)

- **D1. Primary citation for multiclass Brownian Burke.**
  - The ruling names Dauvergne–Virág 2024.
  - This memo uses Seppäläinen–Sorensen, Prob. Math. Phys. 4 (2023) 667–760 (arXiv:2112.10729v5): Thm 7.11 for
    invariance, Lemma 3.6(ii) for projection, Lemma 3.6(iii) for scaling. Both rest on [OY01 Thm 4].
  - dv24 Thm 4.13 / Cor 4.14 / Cor 4.15 is recorded as the cross-check in DZ's notation.
  - Reason: SS23b is published, and its proof (one deterministic identity + induction) is much cheaper to formalize
    than dv24's biHecke Prop 4.10.
  - Mathematically it is the same statement.
- **D2. Statement fidelity.**
  - Proposed: the frozen U6 statement is DZ Thm 2.9's invariance clause only (SH15), plus SH6(a)/(b) as separate
    frozen facts. The uniqueness clause is omitted, because DZ never use it (§1.2).
  - If the author wants the full DZ statement, add SH16 (+4–10k).
- **D3. One step is not in the literature (SH11).** It is a new but routine estimate, sketched in §3.3. BSS's
  exponential analogue, Lemma C.5, relies on EJS20 bounds with no Brownian counterpart in the supplied papers.
- **D4. Inputs dropped relative to BSS24** (none needed for the invariance):
  - exponential LPP, Busemann functions, FS20 Thm 3.2/5.4, Busani's D.4, DV21b Thm 1.7, EJS20;
  - the quadrant coupling (Lemma C.3), Skorokhod representation, the SH process level, BSS Lemma 3.1.
- **D5. Correction to GRAPH/SCOPE.** U6 does not need DOV Thm 1.5/11.1 (M5/PK3); DOV Thm 1.3 (already in the
  package) suffices.

## 6. References used (pinned files)

- dz: Dauvergne–Zhang, arXiv:2412.13032v3 (`scope-dz/dl/dz.txt`), preprint.
- bss: Busani–Seppäläinen–Sorensen, Ann. Probab. 52(1) (2024) 1–66, arXiv:2203.13242v8 (`ak4graph/papers/2203.13242.txt`).
- ss / SS23b: Seppäläinen–Sorensen, "Global structure of semi-infinite geodesics and competition interfaces in BLPP",
  Prob. Math. Phys. 4 (2023) 667–760, arXiv:2112.10729v5 (`ak4graph/papers/2112.10729.txt`). The journal ref was
  checked against the arXiv abstract page on 2026-12-19.
- dv24: Dauvergne–Virág, "The directed landscape from Brownian motion", arXiv:2405.00194v4 (preprint)
  (`ak4graph/papers/2405.00194.txt`).
- dov: Dauvergne–Ortmann–Virág, arXiv:1812.00309v7 (`scope-dz/dl3/dov.txt`):
  - Thm 1.3 (line 123): Airy sheet and coupling;
  - Thm 2.5 (683);
  - Prop 2.7 (706) = [DV21a Prop 4.3];
  - Prop 3.8 (928): quadrangle.
- [OY01] O'Connell–Yor, "Brownian analogues of Burke's theorem", Stoch. Proc. Appl. 96 (2001). Cited via SS23b
  Thm C.2 and dv24 Thm 4.13. Not re-read here.
- [FS20], [Bus21], [DV21b], [EJS20]: cited only through BSS24 (B3, B8, B9). Not needed for the adaptation.
