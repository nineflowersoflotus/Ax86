import Ax86.Verification.Contracts

/- Published disassembly, not a fresh PE extraction:
https://github.com/nineflowersoflotus/bully-skateboard-physics/blob/2dbda1f3d3c4ec34c43d9f9ae83ef0750a7e2b717e63fcff4e09e3df95886dfa/assembly/virtual_8283d0.asm#L7-L8
Source file SHA-256 bb8138a0aab7334510f6036b7d7acb3efd889243f40f68d3b129208592b4fe9d.
data/vtables.tsv row 6 lists this VA at offset 0x10 of 0x0092de58.
The following 0xcc padding is outside the function. -/
namespace Ax86.Virtual8283D0
def entry : Address := 0x008283d0
def bytes : List Word8 := [0x32,0xc0,0xc3]
def clear : Packet := ⟨.linear (.register ⟨.xorByte .al .al, 2⟩), 2⟩
def ret : Packet := ⟨.ret 0, 1⟩
def zeroFlags : Flags := ⟨some false, some true, none, some true, some false, some false⟩

theorem decoding : decodePacket bytes = .ok (clear, [0xc3]) ∧
    decodePacket [0xc3] = .ok (ret, []) :=
  ⟨Encoding.xorAL.decode _, Encoding.ret.decode []⟩

def requires (target : Address) (s : State) : Prop :=
  s.memory entry = some 0x32 ∧ s.memory (entry+1) = some 0xc0 ∧
  s.memory (entry+2) = some 0xc3 ∧ s.memory.read32 (s.regs.read .esp) = some target

def afterXor (s : State) : State :=
  { s with regs := s.regs.write8 .al 0, flags := zeroFlags, eip := entry + 2 }

def result (target : Address) (s : State) : State :=
  { afterXor s with
    eip := target
    regs := (s.regs.write8 .al 0).write .esp (s.regs.read .esp + 4) }

theorem steps (target : Address) (s : State) (ip : s.eip = entry)
    (pre : requires target s) :
    tick s = .ok (afterXor s) ∧ tick (afterXor s) = .ok (result target s) := by
  obtain ⟨a,b,c,stack⟩ := pre
  have first : fetch s.memory entry = .ok clear :=
    fetch_two a b rfl (Encoding.xorAL.decode [])
  have second : fetch s.memory (entry+2) = .ok ret := fetch_one c decoding.2
  constructor
  · unfold tick
    rw [ip, first]
    change dispatch clear s = _
    simp only [dispatch, clear, execute, BitVec.xor_self, ip]
    rfl
  · unfold tick
    change (fetch s.memory (entry+2)).bind (fun p => dispatch p (afterXor s)) = _
    rw [second]
    change dispatch ret (afterXor s) = _
    have hs : (afterXor s).regs.read .esp = s.regs.read .esp := rfl
    have hm : (afterXor s).memory = s.memory := rfl
    simp only [ret, dispatch, hs, hm, stack]
    simp [result, State.setReg, afterXor]

theorem correct (target : Address) (s : State) (ip : s.eip = entry)
    (pre : requires target s) : runFuel 2 s = .ok (result target s) := by
  obtain ⟨h₁,h₂⟩ := steps target s ip pre
  simp only [runFuel, h₁, h₂]

/-- Only AL is cleared. In particular the other 24 bits of EAX need not be zero. -/
theorem effects (target : Address) (s : State) :
    let t := result target s
    t.eip = target ∧ t.memory = s.memory ∧ t.flags = zeroFlags ∧
    t.regs.read .eax = (s.regs.read .eax).extractLsb' 8 24 ++ 0#8 ∧
    cdeclGPR s t := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro r hr
  cases r <;> simp at hr <;> rfl

/-- The first-visit contract additionally rules out a premature stop. -/
theorem contract (target : Address) (h₀ : entry ≠ target) (h₁ : entry + 2 ≠ target) :
    FunctionContract entry target 2 (requires target)
      (fun s t => t = result target s ∧ cdeclGPR s t ∧ t.memory = s.memory) := by
  intro s ip pre
  obtain ⟨a,b⟩ := steps target s ip pre
  have ne₀ : (s.eip == target) = false := by simp [ip, h₀]
  have ne₁ : ((afterXor s).eip == target) = false := by
    exact beq_eq_false_iff_ne.mpr h₁
  have eq : ((result target s).eip == target) = true := by simp [result]
  simp only [runTo, runUntil, ne₀, ne₁, eq, a, b, Bool.false_eq_true,
    if_false, if_true, Trace.prepend]
  exact ⟨trivial, trivial, (effects target s).2.2.2.2, rfl⟩
end Ax86.Virtual8283D0
