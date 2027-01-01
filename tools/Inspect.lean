import Ax86.Binary.Program
import Lean.Data.Json
open Ax86 Lean

private def edgeKind (p : Packet) : String × Nat :=
  match p.action with
  | .branch _ d => ("branch",d.toNat)
  | .jump d => ("jump",d.toNat)
  | .call d => ("call",d.toNat)
  | .ret _ => ("return",0)
  | _ => ("next",0)

-- The driver submits at most 15 bytes per requested address.
def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let bs := (line.trim.splitOn " ").filterMap fun w =>
      w.toNat?.map fun n => BitVec.ofNat 8 n
    let result := match decodePacket bs with
      | .error e => Json.mkObj [("error",toJson (reprStr e))]
      | .ok (p,_) =>
        let (kind,d) := edgeKind p
        Json.mkObj [("length",toJson p.length),("kind",toJson kind),
          ("delta",toJson d),("action",toJson (reprStr p.action))]
    stdout.putStrLn result.compress
    stdout.flush
