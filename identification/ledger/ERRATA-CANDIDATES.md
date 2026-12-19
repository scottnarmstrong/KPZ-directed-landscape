# A-K4 literature errata candidates

These are unverified candidates. Each needs checking against the pinned PDF, first by its writer and then by
an independent verifier, before it is listed as an erratum.

| ID | Source | Printed | Proposed reading | Evidence | Status |
|---|---|---|---|---|---|
| NQR-1 | Nica–Quastel–Remenik arXiv:2002.02922v3, eq. (3.1), p.4 | heat term `−e^{(x_j−x_i)∂²} 1_{x_i>x_j}` (a backward heat kernel) | `−e^{(x_i−x_j)∂²}` | proof of Prop 3.2 derives this; PK5 `nqrFpCdf_eq_mqrCdf` uses it and proves equality with `mqrCdf` | candidate |
| NQR-2 | NQR §3, exponent of `S_{−t,x}(u)` | `zx/t` | `ux/t` | the only reading under which S is the kernel of `e^{x∂²−t∂³/3}`; PK5 `airyKernel_eq_nqrAiryProfile` | candidate |
| NQR-3 | NQR (3.11), p.7 | sum over `1≤p₁≤···≤p_k≤ℓ` | strict `p₁ < ··· < p_k` (inclusion–exclusion over subsets) | PK5 prover; PK5 audit confirmed from rendered PDF | candidate (confirmed by audit) |
| NQR-4 | NQR p.5, the indicator before (3.6) | `1_{z_i ≤ −ã_i, u_j ≤ −ã_j}` | `1_{z_i ≤ ã_i, z_j ≤ ã_j}`, which gives `u ≤ −a` (sign slip, and u_j where z_j belongs) | (3.4) and Thm 2.1's χ̄_a; PK5 audit, rendered PDF | candidate (confirmed by audit) |
| NQR-5 | NQR p.7, CLT limit | `χ₀e^{(a₁−a₂)∂²}χ₀⋯e^{(a_{k−1}−a_k)∂²}` | indices `a_{p₁}−a_{p₂}, …` | PK5 audit | candidate; not used in Lean |
| NQR-6 | NQR (5.8) | factor `∂^{n_i − n_j}` | `∂^{n_i}` | PK4 prover (needed to assemble M2 from M2b); PK4c proves the identity in Lean; audit | candidate (confirmed by audit) |
| NQR-7 | NQR Prop 5.7 | hitting time uses non-strict `B_k ≥ X₀(k+1)` | the identity holds for `x₁ ≠ X₀(1)`; it fails at `x₁ = X₀(1)` (n = 1: LHS 0, RHS 1) | Lean counterexample `rbmG_ne_integral_hitting_at_barrier`; harmless downstream (used under ∫ dη) | candidate (proved in Lean) |
| DZ-1 | Dauvergne–Zhang arXiv:2412.13032 (v1 and v3), Lemma 2.6(4) | `(t − s)^{−1}[(x − y)² − (x − y − (t − s)c)²]` | `[(x − y − (t − s)c)² − (x − y)²]`, as in DOV Lemma 10.2(4) | the one-point law `L = (t−s)^{1/3}TW − (x−y)²/(t−s)` forces the sign; PK6 `map_landscapeShear` (prover) and PK6 audit | candidate (confirmed by audit) |
| DOV-1 | DOV arXiv:1812.00309v7, proof of Thm 11.1, p.63 | coupling with `E a^{sup_K |L−L_n|^{3/4}} → 1` | `|J − J_n|` | PK3 audit; Coupling.lean uses the corrected form | candidate |
| DOV-2 | DOV v7, proof of Thm 11.1, p.63 | "metric composition law, property II" | property III (Definition 10.1); II is independent increments | PK3 audit | candidate (cosmetic) |
| NQR-8 | NQR §3, initial data, p.6 | `X₀^{(ε)}(i) = −2ε⁻¹a_k − ε^{−1/2}b_k` | `+2ε⁻¹a_k` (forced by (3.3), the particle ordering and NQR's single-wedge case) | PK4b prover; audit, rendered PDF | candidate (confirmed by audit) |
| NQR-9 | NQR §3, same sentence, p.6 | block range `2ε⁻¹a_k ≤ i < −2ε⁻¹a_{k+1}` | `−2ε⁻¹a_k ≤ i < −2ε⁻¹a_{k+1}` | PK4b audit, rendered PDF | candidate |
| DZ-2 | Dauvergne–Zhang §3.4, proof of (30) | bounds the left side by `f₁(x) − f₁(x_i)`, then uses "each ϕ_{ϵ,j} is non-decreasing on [x_i − ϵ, x_i]" | false for `j < i`: `ϕ_{ϵ,1}` has slope `−2ϵ⁻²` there, so that bound grows like `2/ϵ`. Gap in the argument only; (30) itself appears to hold (simulation, k = 2). The Lean proof uses a modified profile | PK11 prover; audit | candidate (gap confirmed by audit) |
