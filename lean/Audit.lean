import WXZ
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit public and private declarations by their source module, including
the Gaussian semigroup and Sobolev density proofs. Mathematical hypotheses in theorem types are
tracked separately in the manuscript coverage ledger. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut projectCount : Nat := 0
  let mut semigroupCount : Nat := 0
  let mut densityCount : Nat := 0
  for (decl, info) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? decl | continue
    let moduleName := env.header.moduleNames[idx]!
    let isProject := (`WXZ).isPrefixOf moduleName
    let isSemigroup := (`MarkovSemigroups).isPrefixOf moduleName
    let isDensity := (`ChenH1).isPrefixOf moduleName
    unless isProject || isSemigroup || isDensity do continue
    if let .axiomInfo _ := info then
      throwError "Unexpected axiom {decl} in {moduleName}"
    for ax in ← collectAxioms decl do
      unless permitted.contains ax do
        throwError "{decl} in {moduleName} depends on unexpected axiom {ax}"
    if isProject then projectCount := projectCount + 1
    else if isSemigroup then semigroupCount := semigroupCount + 1
    else densityCount := densityCount + 1
  if projectCount == 0 || semigroupCount == 0 || densityCount == 0 then
    throwError "Expected WXZ, MarkovSemigroups and ChenH1 in the imported environment"
  logInfo m!"Checked axioms for {projectCount} WXZ declarations, {semigroupCount} Gaussian semigroup declarations and {densityCount} Sobolev density declarations"
