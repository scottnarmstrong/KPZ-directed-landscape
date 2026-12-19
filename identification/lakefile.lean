import Lake
open Lake DSL

/-! A-K4: identification of the directed-landscape law. Joins this repository's library
`KPZDirectedLandscape` (the field space, `IsDLLaw`, MQR's formula) with the Dauvergne–Ortmann–Virág
package in `contrib/DirectedLandscapeDOV` (the DOV construction). -/

package KPZIdentification where
  enableArtifactCache := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩,
    ⟨`warn.classDefReducibility, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

require KPZDirectedLandscape from "../lean"

require DirectedLandscapeDOV from "../contrib/DirectedLandscapeDOV"

@[default_target]
lean_lib KPZIdentification where
  globs := #[.andSubmodules `KPZIdentification]
