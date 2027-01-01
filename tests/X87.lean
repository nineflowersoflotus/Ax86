import Ax86.Examples.Scale
open Ax86

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [cw,a,b,op] := line.trim.splitOn " " | throw (IO.userError "bad vector")
    let bytes : List Word8 := [0xd9,0x03,0xd9,0x40,4,(if op.toNat! > 255 then 0xde else 0xd8),BitVec.ofNat 8 op.toNat!,0xd9,0x58,4]
    let s : State := { State.initial with
      regs := fun r => if r = Reg32.eax then 0x1000 else 0x1008
      fpu := { control := BitVec.ofNat 16 cw.toNat! }
      memory := fun addr =>
        if addr.toNat < 10 then bytes[addr.toNat]?
        else if 4100 ≤ addr.toNat && addr.toNat < 4108 then
          some (BitVec.ofNat 8 ((if addr.toNat < 4104 then a else b).toNat! / 256^(addr.toNat%4)))
        else none }
    match runFuel 3 s with
    | .error e => throw (IO.userError (reprStr e))
    | .ok t =>
      match tick t with
      | .error e => throw (IO.userError (reprStr e))
      | .ok u =>
        let status := fun (x : State) =>
          x.fpu.status.low.toNat + (x.fpu.status.c1.getD false).toNat * 512 + x.fpu.status.top.toNat * 2048
        IO.println s!"{(u.memory.read32 4100).get!.toNat} {status t} {status u}"
