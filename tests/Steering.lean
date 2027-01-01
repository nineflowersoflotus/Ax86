import Ax86.CaseStudies.Bully.SteeringBranch
import Ax86.CaseStudies.Bully.SteeringRefinement
open Ax86 Ax86.X87 Ax86.CaseStudies.Bully.Steering

def bytes32 (w : Word32) : List Word8 :=
  (List.range 4).map (fun i => BitVec.ofNat 8 (w.toNat / 256^i))

def main (args : List String) : IO Unit := do
  if args == ["fixture"] then
    for (name, bs) in [("selectCode",selectCode),("signForward",signCode),("signBackward",signCode),("forward",forward),("backward",backward),
        ("common",common),("forwardCoeff",forwardCoeff),("backwardCoeff",backwardCoeff)] do
      IO.println s!"{name} {String.intercalate " " (bs.map (fun b => toString b.toNat))}"
    return
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [cw,back,x,y,f] := line.trim.splitOn " " | throw (IO.userError "bad vector")
    let b := back == "1"
    let xb : Word32 := BitVec.ofNat 32 x.toNat!
    let yb : Word32 := BitVec.ofNat 32 y.toNat!
    let fb : Word32 := BitVec.ofNat 32 f.toNat!
    let .ok ey := widen yb | throw (IO.userError "unsupported y")
    let base := input b xb.msb false
    let s := { base with
      memory := overlay (overlay base.memory lateral (bytes32 xb)) tmp (bytes32 fb)
      fpu := { control := BitVec.ofNat 16 cw.toNat!, slots := fun i => if i == 0 then some ey else none } }
    match runFuel (fuel b) s with
    | .error e => throw (IO.userError (reprStr e))
    | .ok t =>
      IO.println s!"{(t.memory.read32 lateral).get!.toNat} {t.fpu.status.low.toNat} {t.fpu.status.top.toNat}"
