# KPZ-directed-landscape

Lean 4 / Mathlib formalizations of the directed landscape and the KPZ fixed point: the definitions and libraries used
by the formalization of planar first-passage percolation in
[FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations), the identification of the law characterized
by the Matetski–Quastel–Remenik formulas with the directed landscape of Dauvergne, Ortmann and Virág, and a
formalization of the Dauvergne–Ortmann–Virág construction. Everything here is sorry-free and uses only Lean's standard
axioms `propext`, `Classical.choice` and `Quot.sound`. No part of it has been refereed by human mathematicians.

## Main results

- **The identification** (`identification/`). The theorem `KPZIdentification.isDLLaw_iff_eq_dovFieldLaw` says that,
  given a law $P$ with `IsDirectedLandscapeLaw P` (the directed landscape of Dauvergne, Ortmann and Virág,
  Definition 1.4; such a law exists and is unique by `directedLandscape_exists_unique`), a law $\mu$ on continuous
  fields on $\{(x,s;y,t):s<t\}$ satisfies `IsDLLaw` if and only if $\mu$ is $P$ carried to the field space.
  `IsDLLaw` is the characterization used by FPP-fluctuations: the two-time sections over pairwise disjoint time
  intervals are independent; almost surely $K(x,s;y,t)=\sup_z[K(x,s;z,u)+K(z,u;y,t)]$ for all $s<u<t$ and all
  $x,y$; and for every finite wedge $h$ (finitely many sites with real heights), the joint distribution function of
  $\max_i[h_i+K(x_i,s;\xi_j,t)]$ at finitely many points $\xi_j$ is formula (4.7) of Matetski, Quastel and
  Remenik, written as its Fredholm series (A.1). The proof is based on Nica, Quastel and Remenik (existence) and on
  Dauvergne and Zhang (uniqueness), with the changes of route recorded in the ledger. Every input from the literature
  (Dauvergne 2024; the Busani–Seppäläinen–Sorensen argument adapted to Brownian last-passage percolation; the
  multiclass Brownian Burke property of Seppäläinen and Sorensen) is proved in Lean, not assumed.
- **Geodesics** (`identification/`). For fixed $(x,s)$, $(y,t)$ with $s<t$, almost surely there is a path $\pi$,
  continuous on $[s,t]$ with $\pi(s)=x$ and $\pi(t)=y$, such that for every $r\in(s,t)$, $\pi(r)$ is the only $z$
  with $K(x,s;y,t)=K(x,s;z,r)+K(z,r;y,t)$ (`KPZIdentification.Geodesics.ae_exists_unique_geodesic`; the existence
  and uniqueness part of Dauvergne–Ortmann–Virág Theorem 1.7, with Lemma 13.2; the scaling law and the modulus of
  continuity are not formalized).
- **The Dauvergne–Ortmann–Virág construction** (`contrib/DirectedLandscapeDOV/`). Existence, uniqueness and coupling
  of the Airy sheet, its metric composition, and existence and uniqueness of the directed landscape. Contributed by
  Chris Janjigian; see [its README](contrib/DirectedLandscapeDOV/README.md).
- **Tracy–Widom** (`lean/`). For the narrow wedge at the origin, the one-point Matetski–Quastel–Remenik distribution
  function at the origin after time $r>0$, evaluated at $b$, equals $F_{\rm GUE}(r^{-1/3}b)$, where $F_{\rm GUE}$ is
  the Fredholm determinant of the Airy kernel (`KPZDirectedLandscape.Airy.mqrCdf_zeroWedge_eq_tracyWidomGUE`).

## Contents

| Package and directory | Contents | Files | Lines |
| --- | --- | ---: | ---: |
| `lean/`: `FieldProbability` | Borel structure, laws and tightness on spaces of continuous fields; finite-dimensional distributions and dense evaluations | 35 | 3,247 |
| `lean/`: `Brownian` | continuous Brownian law, two-sided Wiener measures with drift, bridges, hitting of linear boundaries, finite Gaussian grids | 45 | 7,496 |
| `lean/`: `Fredholm` | Fredholm determinants, Andréief's identity, determinant bounds and series | 19 | 1,430 |
| `lean/`: `Airy` | the Airy function and kernel, the Tracy–Widom GUE distribution function | 59 | 5,517 |
| `lean/`: `TASEP` | finite-particle TASEP and the one-sided fixed-point formula | 238 | 15,010 |
| `lean/`: `KPZFixedPoint` | the convergence of the multipoint height distribution functions of TASEP, started from packed blocks of particles approximating a finite wedge, to the Matetski–Quastel–Remenik formula for finite-wedge initial data (`tendsto_packedCdf_mqrCdf`) | 196 | 28,074 |
| `lean/`: `Defs`, `Frozen` | the field space, the predicate `IsDLLaw` and the Matetski–Quastel–Remenik distribution function | 49 | 1,324 |
| `identification/`: `KPZIdentification` | the identification theorem and its proof (Brownian last-passage percolation, the Nica–Quastel–Remenik formula, the Dauvergne–Zhang uniqueness argument, the stationary horizon), and the geodesics | 285 | 43,973 |
| `contrib/DirectedLandscapeDOV/` | the Dauvergne–Ortmann–Virág construction, contributed by Chris Janjigian; see its README for the work it adapts | 1,460 | 293,069 |

## What is checked, and how

- **Lean's kernel.** A clean rebuild of `lean/`, `identification/` and `contrib/DirectedLandscapeDOV/` at commit
  `997166f`, with axiom sweeps and a replay of every module through the kernel, passed (recorded in FPP-fluctuations,
  decision D-34); at commit `cb3fac1` the same check covered all 2,381 modules of the three packages (D-K4). This
  establishes that each theorem is proved, as stated in Lean, with only the three standard axioms; it does not
  establish that the statements say what the papers say.
- **Fixed statements.** The 44 definitions of `lean/KPZDirectedLandscape/Frozen/`, and the statement of the
  identification theorem with its 3 definitions (`identification/KPZIdentification/Frozen/`), were approved in exact
  Lean by Scott Armstrong before they were sealed (manifests `lean/frozen-anchors.json` and
  `identification/frozen-anchors.json`). The identification statement also uses `IsDirectedLandscapeLaw` from
  `contrib/`, audited as faithful to Dauvergne–Ortmann–Virág Definition 1.4 (D-K4); the files outside
  `identification/` that carry its meaning are pinned in `identification/ledger/EXTERNAL-PINS.json`. An independent
  AI audit of the sealed identification theorem passed, with notes, and the Matetski–Quastel–Remenik distribution
  function was checked against the paper (`identification/ledger/MQRCDF-CHECK.md`). The geodesic, Tracy–Widom and
  TASEP-limit theorems are kernel-checked, but their statements were not fixed or approved in advance; the geodesic
  theorem had an independent audit, passed with notes.
- **Proof routes.** For the identification, departures from the routes of the cited papers and the author's rulings
  are recorded in D-K4 ([`lean/ledger/DECISIONS.md`](lean/ledger/DECISIONS.md)) and
  [`identification/ledger/`](identification/ledger/), with unverified candidate errata in
  `identification/ledger/ERRATA-CANDIDATES.md`; the rulings on the libraries in `lean/` are recorded in
  FPP-fluctuations.

## Building

The toolchain is `leanprover/lean4:v4.35.0-rc2` and Mathlib is pinned at `065356127b`.

```sh
(cd lean && lake exe cache get && lake build KPZDirectedLandscape)
(cd identification && lake exe cache get && lake build KPZIdentification)  # builds the modules of lean/ and contrib/ it imports
```

The package in `contrib/DirectedLandscapeDOV/` can also be built on its own; see its README.

## How the code was written

The Lean code in `lean/` and `identification/` was written by AI agents (OpenAI Codex and Anthropic Claude models),
directed by Scott Armstrong. The libraries in `lean/` were begun in FPP-fluctuations (branch `landscape`, commit
`79349391`) and moved here by a mechanical rename, checked by reversing the renames byte for byte; most of
`KPZFixedPoint` and `Airy`, and the frozen definition files, were written here afterwards. The package
in `contrib/DirectedLandscapeDOV/` was contributed by Chris Janjigian in
[pull request #1](https://github.com/scottnarmstrong/KPZ-directed-landscape/pull/1); its README describes its origin
and credits the work it adapts, including that of Yuchen Liao.

## Credit

The DirectedLandscapeDOV package in `contrib/` was contributed by Chris Janjigian in
[pull request #1](https://github.com/scottnarmstrong/KPZ-directed-landscape/pull/1); its README credits the code it
adapts.

Some statements, names and proof routes follow [cjanjigi/KPZ](https://github.com/cjanjigi/KPZ) by Chris Janjigian
(commit `83ea996`). Each file whose code is adapted from it carries the header
`-- Adapted from cjanjigi/KPZ (Chris Janjigian), <path> at commit 83ea996.`, and the statement shapes and names that
follow it are: the dense-evaluation and law-extension lemmas, the box coverings and the restriction bounds of
`FieldProbability`; the statement of Andréief's identity in `Fredholm`; the projective-limit theorem
`existsUnique_projective_limit_probability_measure` and the chaining file names; the Brownian natural filtration, the
strong Markov statement, the two-sided Brownian bridge characterization, the theorem `existsUnique_isBrownianReal_eval`
and the linear-boundary hitting bound in `Brownian`.

## Notes

Docstrings that cite line numbers of `landscape.tex` refer to the paper pinned in FPP-fluctuations,
[`paper/landscape/landscape.tex`](https://github.com/scottnarmstrong/FPP-fluctuations/blob/main/paper/landscape/landscape.tex).

## License

Apache-2.0 (see `LICENSE`).

## Authors

Scott Armstrong, CNRS and Laboratoire Jacques-Louis Lions, Sorbonne Université; Courant Institute School of
Mathematics, Computing, and Data Science, New York University.

Christopher Janjigian, Department of Mathematics, Purdue University.

Scott Armstrong was supported by the European Research Council (ERC) under the European Union's Horizon Europe research and
innovation programme, grant agreement No. 101200828.
