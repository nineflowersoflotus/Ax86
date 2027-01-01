import Ax86.Verification.Certificate
import Ax86.Examples.Conditional
namespace Ax86.Generated
open VC
-- External SHA-256: 7c883d3ce468a7d8f1912676b444305fcc06893338bcffca9bc3a92a50acc46a
private def packetOf (bs : List Word8) : Packet :=
  match decodePacket bs with
  | .ok (p,_) => p
  | .error _ => ⟨.ret 0,1⟩ -- unreachable in a certified site
def site4096 : Site := ⟨4096,[133, 210],packetOf [133, 210],by ax86_decode,by decide⟩
def site4098 : Site := ⟨4098,[116, 2],packetOf [116, 2],by ax86_decode,by decide⟩
def site4100 : Site := ⟨4100,[137, 17],packetOf [137, 17],by ax86_decode,by decide⟩
def site4102 : Site := ⟨4102,[195],packetOf [195],by ax86_decode,by decide⟩
def graph : Graph := fun pc => [site4096,site4098,site4100,site4102].find? (fun s => s.pc == pc)
def plan := unfoldCFG graph 4 4096

open Examples.Conditional
def Pre (s : State) := Examples.Conditional.Pre s 0x3000
def Post (s t : State) := Examples.Conditional.Post s 0x3000 t
theorem discharge (s : State) (h : Pre s) : generate plan (Post s) s := by
  exact Examples.Conditional.obligations h
theorem verified (s : State) (h : Pre s) : Total (Post s) s :=
  sound (discharge s h : generate plan (Post s) s)
theorem binary (s : State) (h : Pre s) :
    ∃ n t, runFuel n s = .ok t ∧ Post s t := (verified s h).run
theorem trace (s : State) (h : Pre s) :
    ∃ sites t, Follows plan (fun _ => none) s sites t ∧
      Expr.eval s (summary (sites.map Site.packet)) = .ok t ∧
      runFuel sites.length s = .ok t ∧ Post s t := certified_run (discharge s h)
#print axioms trace
#print axioms binary
end Ax86.Generated
