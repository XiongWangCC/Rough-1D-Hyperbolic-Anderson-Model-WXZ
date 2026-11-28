import WXZ
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit all WXZ declarations imported through the public package entry point.
Run `lake env lean Audit.lean` after `lake build WXZ`. Mathematical hypotheses
remain visible in the theorem types and in the manuscript coverage ledger. -/

open Lean Elab Command

run_cmd do
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (decl, info) in (← getEnv).constants.map₁ do
    if (`WXZ).isPrefixOf decl then
      if let .axiomInfo _ := info then
        throwError "Unexpected project axiom {decl}"
      for ax in ← collectAxioms decl do
        unless permitted.contains ax do
          throwError "{decl} depends on unexpected axiom {ax}"
      checked := checked + 1
  if checked == 0 then throwError "The package exported no WXZ declarations"
  logInfo m!"Checked axioms for {checked} WXZ declarations"
