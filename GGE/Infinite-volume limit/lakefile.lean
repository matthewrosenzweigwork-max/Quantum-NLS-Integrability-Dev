import Lake
open Lake DSL

package nlsGge where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib CP7 where
  roots := #[`CP7]

lean_lib NlsGge where
  globs := #[.submodules `NlsGge]

lean_lib Armstrong where
  globs := #[.submodules `Armstrong]
