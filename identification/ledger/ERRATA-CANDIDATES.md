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
| NQR-6 | NQR (5.8) | factor `∂^{n_i − n_j}` | `∂^{n_i}` | PK4 prover (needed to assemble M2 from M2b) | candidate |
| NQR-7 | NQR Prop 5.7 | hitting time uses non-strict `B_k ≥ X₀(k+1)` | the identity holds for `x₁ ≠ X₀(1)`; it fails at `x₁ = X₀(1)` (n = 1: LHS 0, RHS 1) | Lean counterexample `rbmG_ne_integral_hitting_at_barrier`; harmless downstream (used under ∫ dη) | candidate (proved in Lean) |
