import Ax86.Verification.Structured
import Ax86.Verification.Certificate
import Ax86.Examples.Fill
namespace Ax86.Generated
open VC
-- External SHA-256: b8496f1491f6120abc569a14da62770679db074602bb77aa0ad5c2957303235c
private def packetOf (bs : List Word8) : Packet :=
  match decodePacket bs with
  | .ok (p,_) => p
  | .error _ => ⟨.ret 0,1⟩ -- unreachable in a certified site
def site4096 : Site := ⟨4096,[133, 210],packetOf [133, 210],by ax86_decode,by decide⟩
def site4098 : Site := ⟨4098,[116, 6],packetOf [116, 6],by ax86_decode,by decide⟩
def site4100 : Site := ⟨4100,[74],packetOf [74],by ax86_decode,by decide⟩
def site4101 : Site := ⟨4101,[137, 20, 145],packetOf [137, 20, 145],by ax86_decode,by decide⟩
def site4104 : Site := ⟨4104,[235, 246],packetOf [235, 246],by ax86_decode,by decide⟩
def site4106 : Site := ⟨4106,[195],packetOf [195],by ax86_decode,by decide⟩
def graph : Graph := fun pc => [site4096,site4098,site4100,site4101,site4104,site4106].find? (fun s => s.pc == pc)
def plan := expand graph (some 4096) 6 4096
open Examples.Fill
def Pre (s : State) := Examples.Fill.Pre s 0x3000
def Post (s t : State) := Examples.Fill.Post s 0x3000 t
def discharge (s : State) (h : Pre s) : LoopProof plan (Post s) s := by
  have layout : plan = body := by
    change Plan.line Examples.Conditional.test (.node je _) = Plan.line Examples.Conditional.test (.node je _)
    congr 2
    funext b
    cases b <;> rfl
  rw [layout]
  exact ⟨Inv s,rank,initial h,iteration h⟩
theorem verified (s : State) (h : Pre s) : Total (Post s) s :=
  (discharge s h : LoopProof plan (Post s) s).total
theorem binary (s : State) (h : Pre s) :
    ∃ n t, runFuel n s = .ok t ∧ Post s t := (verified s h).run
#print axioms binary
end Ax86.Generated
