import Ax86.CaseStudies.Bully.ImpulseImage
import Ax86.Binary.Image
import Ax86.Verification.Structured
import Ax86.Verification.Certificate
namespace Ax86.Generated
open VC
-- External SHA-256: 457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b
private def packetOf (bs : List Word8) : Packet :=
  match decodePacket bs with
  | .ok (p,_) => p
  | .error _ => ⟨.ret 0,1⟩ -- unreachable in a certified site
def site4630505 : Site := ⟨4630505,[217, 134, 88, 1, 0, 0],packetOf [217, 134, 88, 1, 0, 0],by ax86_decode,by decide⟩
def site4630511 : Site := ⟨4630511,[217, 232],packetOf [217, 232],by ax86_decode,by decide⟩
def site4630513 : Site := ⟨4630513,[222, 241],packetOf [222, 241],by ax86_decode,by decide⟩
def site4630515 : Site := ⟨4630515,[217, 92, 36, 16],packetOf [217, 92, 36, 16],by ax86_decode,by decide⟩
def site4630519 : Site := ⟨4630519,[217, 68, 36, 16],packetOf [217, 68, 36, 16],by ax86_decode,by decide⟩
def site4630523 : Site := ⟨4630523,[217, 192],packetOf [217, 192],by ax86_decode,by decide⟩
def site4630525 : Site := ⟨4630525,[216, 140, 36, 192, 0, 0, 0],packetOf [216, 140, 36, 192, 0, 0, 0],by ax86_decode,by decide⟩
def site4630532 : Site := ⟨4630532,[217, 92, 36, 4],packetOf [217, 92, 36, 4],by ax86_decode,by decide⟩
def site4630536 : Site := ⟨4630536,[217, 192],packetOf [217, 192],by ax86_decode,by decide⟩
def site4630538 : Site := ⟨4630538,[216, 140, 36, 196, 0, 0, 0],packetOf [216, 140, 36, 196, 0, 0, 0],by ax86_decode,by decide⟩
def site4630545 : Site := ⟨4630545,[217, 92, 36, 8],packetOf [217, 92, 36, 8],by ax86_decode,by decide⟩
def site4630549 : Site := ⟨4630549,[216, 140, 36, 200, 0, 0, 0],packetOf [216, 140, 36, 200, 0, 0, 0],by ax86_decode,by decide⟩
def site4630556 : Site := ⟨4630556,[217, 92, 36, 12],packetOf [217, 92, 36, 12],by ax86_decode,by decide⟩
def site4630560 : Site := ⟨4630560,[217, 68, 36, 4],packetOf [217, 68, 36, 4],by ax86_decode,by decide⟩
def site4630564 : Site := ⟨4630564,[216, 134, 36, 1, 0, 0],packetOf [216, 134, 36, 1, 0, 0],by ax86_decode,by decide⟩
def site4630570 : Site := ⟨4630570,[217, 158, 36, 1, 0, 0],packetOf [217, 158, 36, 1, 0, 0],by ax86_decode,by decide⟩
def site4630576 : Site := ⟨4630576,[217, 134, 40, 1, 0, 0],packetOf [217, 134, 40, 1, 0, 0],by ax86_decode,by decide⟩
def site4630582 : Site := ⟨4630582,[216, 68, 36, 8],packetOf [216, 68, 36, 8],by ax86_decode,by decide⟩
def site4630586 : Site := ⟨4630586,[217, 158, 40, 1, 0, 0],packetOf [217, 158, 40, 1, 0, 0],by ax86_decode,by decide⟩
def graph : Graph := fun pc => [site4630505,site4630511,site4630513,site4630515,site4630519,site4630523,site4630525,site4630532,site4630536,site4630538,site4630545,site4630549,site4630556,site4630560,site4630564,site4630570,site4630576,site4630582,site4630586].find? (fun s => s.pc == pc)
def plan := expand graph (some 4630592) 19 4630505
end Ax86.Generated

namespace Ax86.Generated
def fileSites : List VC.Site := [site4630505,site4630511,site4630513,site4630515,site4630519,site4630523,site4630525,site4630532,site4630536,site4630538,site4630545,site4630549,site4630556,site4630560,site4630564,site4630570,site4630576,site4630582,site4630586]
theorem file_fetch {b l} {m : Memory} (ok : Image.accepts b l fileSites = true)
    (loaded : ∀ a w, Image.code b l a = some w → m a = some w)
    {i : VC.Site} (hi : i ∈ fileSites) : fetch m i.pc = .ok i.packet :=
  Image.fetch_file ok loaded hi
end Ax86.Generated

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one image path")
  let b ← IO.FS.readBinFile file
  let some layout := Ax86.Image.pe b | throw (IO.userError "invalid PE")
  unless Ax86.Image.matchesAt (Ax86.Image.code b layout) 0x46a7e9
      Ax86.CaseStudies.Bully.Velocity.horizontal do
    throw (IO.userError "horizontal impulse block mismatch")
  IO.println "Checked contiguous 87-byte horizontal input"
  Ax86.Image.checkFile file "pe" 4194304 8785457 Ax86.Generated.fileSites

namespace Ax86.Generated
set_option maxRecDepth 4096
theorem impulse_bytes : fileSites.flatMap (·.bytes) =
    Ax86.CaseStudies.Bully.Velocity.impulse.take 87 := rfl
theorem impulse_length : fileSites.length = 19 := rfl
#print axioms impulse_bytes
end Ax86.Generated
