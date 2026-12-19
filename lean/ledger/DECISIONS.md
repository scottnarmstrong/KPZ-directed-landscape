# Decisions

## D-K2

Freeze of the directed-landscape definitions. Approved by Scott Armstrong on 2026-12-14.

- Approved code: the declarations of the three files below, as they stood at commit `4437eec` (the definitions of the
  field space, the predicate `IsDLLaw` and the MQR Fredholm distribution function, with their auxiliary definitions):
  - `lean/KPZDirectedLandscape/Defs/Field.lean` at `4437eec`: SHA-256 `66c6a34904a232032ee5aec89961ef8e948238fe6869fe7aac12cd533ac1045a`
  - `lean/KPZDirectedLandscape/Defs/Fredholm.lean` at `4437eec`: SHA-256 `e25ba10528b60422803d08350b32fa92280460b71f063177760d7dff223c4f78`
  - `lean/KPZDirectedLandscape/Defs/DirectedLaw.lean` at `4437eec`: SHA-256 `a55ff66d4717ef0004fcfed7371dfa3649f07321ed39a5e297ed4b225ccfc69d`
- These files were approved in FPP-fluctuations and moved here by a mechanical rename (`FPPFluctuations.Landscape` →
  `KPZDirectedLandscape`, module prefix `FPPFluctuations.Landscape.Draft.Defs.` → `KPZDirectedLandscape.Defs.`), checked by
  reversing the rename byte for byte. No other change.
- Frozen: the 44 definitions, one per module under `lean/KPZDirectedLandscape/Frozen/Defs/`, each with one entry in
  `lean/frozen-anchors.json`. The four supporting theorems of these files are not frozen; they are kept in
  `KPZDirectedLandscape.Defs.FredholmLemmas` and `KPZDirectedLandscape.Defs.DirectedLawLemmas`.
- The full approval record, with the author's other rulings on the landscape formalization, is kept with the
  FPP-fluctuations campaign; this entry is a deliberate summary of it.

## D-K4 (Scott Armstrong, 2026-12-19, in session): A-K4, identification with the Dauvergne–Ortmann–Virág landscape
- Form (iii): the DOV directed-landscape law, carried to `Field = C(R4up, ℝ)`, is the unique `IsDLLaw` law.
- Approved as written: four declarations in the package `identification/`, library `KPZIdentification`:
  - `r4upToDOV`, `dovToField`, `dovFieldLaw` (definitions, SEALED);
  - `isDLLaw_iff_eq_dovFieldLaw` (theorem, DRAFT_SORRY at the freeze; SEALED 2026-12-19, see below).

  They are frozen one per file under `identification/KPZIdentification/Frozen/`. Each has one entry in
  `identification/frozen-anchors.json`. The frozen types and values equal the approved draft's.
- The package requires `../lean` (KPZDirectedLandscape) and `../contrib/DirectedLandscapeDOV` (PathLaws).
- The statement unfolds to `PathLaws.DL.Draft.IsDirectedLandscapeLaw`, which was audited FAITHFUL to DOV Definition 1.4.
  `directedLandscape_exists_unique` uses only the standard axioms (checked 2026-12-19).
- The meaning-carrying files outside the package are pinned by SHA-256 in `identification/ledger/EXTERNAL-PINS.json`.
  Editing any of them changes what A-K4 says.
- Scope rule (author): everything proved in the FPP-fluctuations PDFs is formalized there. A-K4 is literature
  (DOV, Dauvergne–Zhang Thm 1.3, Nica–Quastel–Remenik), so it is proved here without FPP's Theorem B.
- The statement audit found no required changes. Its watch items:
  - `mqrCdf` must be exactly MQR's formula: checked against the source, PASS (identification/ledger/MQRCDF-CHECK.md).
  - Dauvergne–Zhang's proof uses whole-past independence, which must be derived from `increment_independent`.
- Provenance correction (2026-12-19): the anchors' source field cited Nica–Quastel–Remenik as arXiv:2002.03888,
  which is an unrelated paper; the correct number is arXiv:2002.02922. The DOV version cited is now v7, the text
  that was audited. Metadata only: no frozen file or hash changed.
- Seal (2026-12-19): `isDLLaw_iff_eq_dovFieldLaw` is SEALED with the approved statement and no added hypothesis.
  - Existence: `Existence/Assembly/Main.lean` (NQR's formula and its kernel limit). Uniqueness: `DZ/Uniqueness/Main.lean`
    (the argument for Dauvergne–Zhang Thm 1.1; the source field cites their Thm 1.3).
  - Independent seal audit: PASS WITH NOTES. Its two required record fixes are in the seal commit: two pins missing from
    EXTERNAL-PINS.json (files unchanged since the freeze), and the library's root module `KPZIdentification.lean`.
  - PROVED (2026-12-19) at cb3fac1: clean rebuild of `identification`, `lean` and `contrib/DirectedLandscapeDOV` from
    source, axiom sweeps, and kernel replay of all 2,381 modules. The import guard first failed in the fresh clone,
    because it looked for the two path packages under `.lake/packages`; it passed on the same build once they were linked
    there. The guard now finds path packages by their directory.
- Route ruling (Scott, 2026-12-19, "adaptation"):
  - Dauvergne–Zhang Theorem 2.9 (stationary-horizon invariance) is proved by a documented Brownian adaptation of
    Busani–Seppäläinen–Sorensen 2024. It uses Brownian LPP and Dauvergne–Virág 2024's multiclass Brownian Burke
    property in place of exponential LPP.
  - The adaptation is recorded as a deviation, with each step matched to its source in BSS24.
  - Dauvergne 2024's Airy₂–Brownian bounded-density result is in scope as a literature input.
  - The identification fact (NQR) is proved via Brownian LPP.
  - Re-scope estimate: about 140k new lines (90k–230k).
- Deviation record for DZ Thm 2.9 (2026-12-19, under the "adaptation" ruling). The full memo is
  identification/ledger/THM29-ADAPTATION.md.
  - The node proved is what DZ use: invariance of a fixed k-tuple at a fixed time, Brownian marginals,
    and the two-type pair law. DZ's uniqueness clause is never used and is not proved.
  - Multiclass Brownian Burke is cited from Seppäläinen–Sorensen, Prob. Math. Phys. 4 (2023), Thm 7.11,
    with Dauvergne–Virág 2024 Cor 4.15 as a cross-check.
  - The limit step uses DOV Thm 1.3 (the Airy sheet coupling) rather than DOV Thm 1.5/11.1. For every N,
    the scaled Brownian queue tuple equals DZ's R in law, so no convergence to the stationary horizon
    is needed.
  - Node SH11 (tightness of the exit point for Brownian LPP with stationary data) is NOT in the literature.
    It is proved here from DOV Prop 2.7 and Thm 2.5 (memo §3.3); this is the one uncited step.
- Route rulings (Scott, 2026-12-19):
  - (1) Dauvergne 2024 input: the mixture form U7m. The Airy₂ increment has a bounded density against a mixture
    of variance-2 Brownian motions with a random drift that has exponential tails. This is proved via Dau24 §3.
    It replaces the literal Dau24 Cor 1.3. DZ Lemma 4.5 is restated pathwise (4.5′). The design is in
    identification/ledger/DAU24-PLAN.md.
  - (2) NQR Thm 2.1/5.1 (the finite-N Brownian LPP formula from several starting points) is derived as a
    low-density limit of the host's proved TASEP formula. The cited Warren / Ferrari–Spohn–Weiss proofs are not
    followed. The design is in identification/ledger/NQR-FORMULA-ROUTE.md.
  - Both are recorded deviations of proof route; the statements consumed are mathematically justified in the
    design files.
