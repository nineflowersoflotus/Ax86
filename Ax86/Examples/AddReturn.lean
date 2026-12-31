import Ax86.Verification.Program

namespace Ax86.AddReturn
/-- MOV EAX,10 / ADD EAX,20 / RET at address zero. -/
def bytes : List Word8 := [0xb8,10,0,0,0,0x83,0xc0,20,0xc3]

def image (backing : Memory) : Memory := fun a =>
  match bytes[a.toNat]? with
  | some b => some b
  | none => backing a

def mov : Packet := ⟨.linear (.register ⟨.movImm .eax 10, 5⟩), 5⟩
def add : Packet := ⟨.linear (.register ⟨.alu .add .eax (.imm 20), 3⟩), 3⟩
def ret : Packet := ⟨.ret 0, 1⟩

theorem decode_bytes :
    decodePacket bytes = .ok (mov, [0x83,0xc0,20,0xc3]) ∧
    decodePacket [0x83,0xc0,20,0xc3] = .ok (add, [0xc3]) ∧
    decodePacket [0xc3] = .ok (ret, []) := by
  exact ⟨rfl, rfl, rfl⟩

theorem fetch_bytes (m : Memory) :
    fetch (image m) 0 = .ok mov ∧ fetch (image m) 5 = .ok add ∧
    fetch (image m) 8 = .ok ret := by
  exact ⟨rfl, rfl, rfl⟩

/-- All initial flags and registers are allowed. The stack must supply the target. -/
theorem correct (m : Memory) (r : Registers) (f : Flags) (target : Address)
    (stack : (image m).read32 (r.read .esp) = some target) :
    runFuel 3 ⟨r, 0, f, image m, {}⟩ =
      .ok ⟨(r.write .eax 30).write .esp (r.read .esp + 4), target,
        addFlags 10 20, image m, {}⟩ := by
  let t : State := ⟨(r.write .eax 10).write .eax 30, 8, addFlags 10 20, image m, {}⟩
  change runFuel 1 t = _
  have ht : tick t = dispatch ret t := rfl
  rw [runFuel, ht]
  have sp : t.regs.read .esp = r.read .esp := rfl
  have last : t.regs = r.write .eax 30 := by
    funext d
    cases d <;> rfl
  have h : t.memory.read32 (r.read .esp) = some target := stack
  simp only [ret, dispatch, sp, h, State.setReg]
  rw [last]
  simp [runFuel, t]
end Ax86.AddReturn
