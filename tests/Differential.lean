import Ax86
open Ax86

private def encode (f : Flags) : List Nat :=
  [f.cf, f.pf, f.af, f.zf, f.sf, f.ofl].map fun x =>
    match x with
    | none => 2
    | some b => b.toNat

/-- Read GPRs, flags, fuel, stack words and instruction bytes from the reference driver. -/
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let ns := (line.trim.splitOn " ").map String.toNat!
    let regs := [Reg32.eax,.ecx,.edx,.ebx,.esp,.ebp,.esi,.edi]
    let bits := ns[8]!
    let bit := fun i => some (bits.testBit i)
    let fuel := ns[9]!
    let bs := (ns.drop 12).map (BitVec.ofNat 8)
    let s : State := {
      regs := fun r => BitVec.ofNat 32 ns[regs.idxOf r]!
      flags := ⟨bit 0, bit 2, bit 4, bit 6, bit 7, bit 11⟩
      eip := 4096
      memory := fun a =>
        if 0x2000 ≤ a.toNat && a.toNat < 0x2008 then
          some (BitVec.ofNat 8 (ns[10 + (a.toNat - 0x2000)/4]! / 256^(a.toNat % 4)))
        else bs[(a - 4096).toNat]? }
    match runFuel fuel s with
    | .error e => throw (IO.userError (reprStr e))
    | .ok t =>
      let values := (regs.map fun r => (t.regs.read r).toNat) ++ [t.eip.toNat] ++ encode t.flags ++
        [0x2000,0x2004].map (fun a => (t.memory.read32 a).get!.toNat)
      IO.println (String.intercalate " " (values.map toString))
