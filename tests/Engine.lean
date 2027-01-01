import Ax86
open Ax86

private def executeCase (id v : Nat) : IO Unit := do
  let (bytes,pc) := match id with
    | 0 => (Examples.Conditional.bytes,0x1000)
    | 1 => (Examples.Fill.bytes,0x1000)
    | _ => (Examples.CallPair.bytes,0x1004)
  let s : State := {
    flags := {}
    regs := fun r => match r with
      | .ecx => if id == 2 then BitVec.ofNat 32 v else 0x2100
      | .edx => BitVec.ofNat 32 v
      | .esp => 0x2400
      | _ => 0
    eip := pc
    memory := fun p =>
      if 0x2000 ≤ p && p < 0x3000 then
        some (if 0x2400 ≤ p && p < 0x2404 then (if p == 0x2401 then 0x30 else 0) else 0xa5)
      else bytes[(p - 0x1000).toNat]? }
  let t := runTo 0x3000 200 s
  let u := t.finalState
  let regs := [Reg32.eax,.ecx,.edx,.ebx,.esp,.ebp,.esi,.edi]
  let data := (List.range 34).map fun i => (u.memory.read32 (0x20fc+BitVec.ofNat 32 (4*i))).get!.toNat
  let result := [u.eip.toNat,t.history.length] ++ (regs.map fun r => (u.regs r).toNat) ++
    [(u.memory.read32 0x23fc).get!.toNat] ++ data
  IO.println (String.intercalate " " (result.map toString))

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let ns := (line.trim.splitOn " ").map String.toNat!
    executeCase ns[0]! ns[1]!
