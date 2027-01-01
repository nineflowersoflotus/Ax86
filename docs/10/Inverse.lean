import Ax86.Verification.Structured
import Ax86.Verification.Certificate
import Ax86.CaseStudies.Bully.InverseFlow
namespace Ax86.Generated
open VC
-- External SHA-256: 457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b
private def packetOf (bs : List Word8) : Packet :=
  match decodePacket bs with
  | .ok (p,_) => p
  | .error _ => ⟨.ret 0,1⟩ -- unreachable in a certified site
def site4630513 : Site := ⟨4630513,[222, 241],packetOf [222, 241],by ax86_decode,by decide⟩
def site4630515 : Site := ⟨4630515,[217, 92, 36, 16],packetOf [217, 92, 36, 16],by ax86_decode,by decide⟩
def site4630519 : Site := ⟨4630519,[217, 68, 36, 16],packetOf [217, 68, 36, 16],by ax86_decode,by decide⟩
def graph : Graph := fun pc => [site4630513,site4630515,site4630519].find? (fun s => s.pc == pc)
def plan := expand graph (some 4630523) 3 4630513
open CaseStudies.Bully.Velocity
def Pre (s : State) := ∃ b p l m, InverseFlow.Pre s b p l m
def Post (s t : State) :=
  ∃ b p l m, InverseFlow.Pre s b p l m ∧ InverseFlow.Post s b p t
theorem discharge (s : State) (h : Pre s) : generate plan (Post s) s := by
  obtain ⟨b,p,l,m,h⟩ := h
  apply VC.chain (a := InverseFlow.plan) (b := .done) (InverseFlow.obligations h)
  intro t result
  exact ⟨b,p,l,m,h,result⟩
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
