import Ax86.Verification.Structured
import Ax86.Verification.Certificate
import Ax86.Examples.CallPair
namespace Ax86.Generated
open VC
-- External SHA-256: 4a472d7e27339bf8f589c164b429fa27d96baae1677a478b6e369ee00b1d9fee
private def packetOf (bs : List Word8) : Packet :=
  match decodePacket bs with
  | .ok (p,_) => p
  | .error _ => ⟨.ret 0,1⟩ -- unreachable in a certified site
def site4100 : Site := ⟨4100,[232, 247, 255, 255, 255],packetOf [232, 247, 255, 255, 255],by ax86_decode,by decide⟩
def site4096 : Site := ⟨4096,[141, 65, 1],packetOf [141, 65, 1],by ax86_decode,by decide⟩
def site4099 : Site := ⟨4099,[195],packetOf [195],by ax86_decode,by decide⟩
def site4105 : Site := ⟨4105,[64],packetOf [64],by ax86_decode,by decide⟩
def site4106 : Site := ⟨4106,[195],packetOf [195],by ax86_decode,by decide⟩
def graph : Graph := fun pc => [site4100,site4096,site4099,site4105,site4106].find? (fun s => s.pc == pc)
def plan := expand graph none 5 4100
def Pre (s : State) := Examples.CallPair.Pre s 0x3000
def Post (s t : State) := Examples.CallPair.Post s 0x3000 t
theorem discharge (s : State) (h : Pre s) : generate plan (Post s) s :=
  Examples.CallPair.obligations h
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
