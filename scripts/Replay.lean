import LeanChecker

/-!
Replay one named module with the same Lean kernel routine used by leanchecker.
The driver in verify.py launches a fresh process per module, including the
umbrella import. This file is a verification tool outside the proof library.
-/

open Lean

#eval show IO Unit from do
  let some mod ← IO.getEnv "PASSAGE_REPLAY_MODULE"
    | throw <| IO.userError "Use python scripts/verify.py --replay"
  unless (`Passage).isPrefixOf mod.toName do
    throw <| IO.userError "Expected a Passage module"
  replayFromImports mod.toName
  IO.println s!"checked {mod}"
