# A-K4 literature errata candidates

These are unverified candidates. Each needs checking against the pinned PDF, first by its writer and then by
an independent verifier, before it is listed as an erratum.

| ID | Source | Printed | Proposed reading | Evidence | Status |
|---|---|---|---|---|---|
| NQR-1 | Nica–Quastel–Remenik arXiv:2002.02922v3, eq. (3.1) | heat term `−e^{(x_j−x_i)∂²} 1_{x_i>x_j}` (a backward heat kernel) | `−e^{(x_i−x_j)∂²}` | proof of Prop 3.2 derives this; PK5 `nqrFpCdf_eq_mqrCdf` uses it and proves equality with `mqrCdf` | candidate |
| NQR-2 | NQR §3, exponent of `S_{−t,x}(u)` | `zx/t` | `ux/t` | the only reading under which S is the kernel of `e^{x∂²−t∂³/3}`; PK5 `airyKernel_eq_nqrAiryProfile` | candidate |
| NQR-3 | NQR (3.11) and the indicator before (3.6) | sum over `p₁ ≤ … ≤ p_k`; indicator `1_{z_i ≤ −ã_i}` | strict `p₁ < … < p_k`; `z_i ≤ ã_i` (giving `u_i ≤ −a_i`) | inclusion–exclusion and the change of variables (prover report, PK5) | candidate; not yet used in Lean |
