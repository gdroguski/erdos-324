import Lake
open Lake DSL

package «erdos-324-openai» where
  version := v!"1.0.1"

-- The upstream package checks out and patches dependencies relative to its own root.
@[default_target]
target Erdos324Unconditional pkg : Unit := do
  let code ← IO.Process.spawn {cmd := "bash", args := #[(pkg.dir / "verify.sh").toString]}
  unless (← code.wait) == 0 do
    error "Erdős 324 bridge verification failed"
  return Job.pure ()
