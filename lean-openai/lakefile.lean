import Lake
open Lake DSL

package «erdos-324-openai» where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩]

require OAI from git
  "https://github.com/openai/math.git" @ "0a7d702ba75db81ba09de7600adeefcd637588c1" / "lean"

@[default_target]
lean_lib Erdos324Unconditional where
  roots := #[`Erdos324Unconditional]
