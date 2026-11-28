import WXZ
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit public and private declarations by their source module, including
the vendored Gaussian proof. Mathematical hypotheses in theorem types are
tracked separately in the manuscript coverage ledger. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut projectCount : Nat := 0
  let mut portCount : Nat := 0
  for (decl, info) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? decl | continue
    let moduleName := env.header.moduleNames[idx]!
    let isProject := (`WXZ).isPrefixOf moduleName
    let isPort := (`MarkovSemigroups).isPrefixOf moduleName
    unless isProject || isPort do continue
    if let .axiomInfo _ := info then
      throwError "Unexpected axiom {decl} in {moduleName}"
    for ax in ← collectAxioms decl do
      unless permitted.contains ax do
        throwError "{decl} in {moduleName} depends on unexpected axiom {ax}"
    if isProject then projectCount := projectCount + 1
    else portCount := portCount + 1
  if projectCount == 0 || portCount == 0 then
    throwError "Expected imports from both WXZ and its Gaussian semigroup dependency"
  logInfo m!"Checked axioms for {projectCount} declarations in WXZ modules and {portCount} in the Gaussian semigroup port"
