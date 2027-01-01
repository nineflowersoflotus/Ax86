import Ax86.Verification.Certificate
namespace Ax86.Generated
open VC
-- External SHA-256: 457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b
private def packetOf (bs : List Word8) : Packet :=
  match decodePacket bs with
  | .ok (p,_) => p
  | .error _ => ⟨.ret 0,1⟩ -- unreachable in a certified site
def site8955008 : Site := ⟨8955008,[139, 193],packetOf [139, 193],by ax86_decode,by decide⟩
def site8955010 : Site := ⟨8955010,[217, 0],packetOf [217, 0],by ax86_decode,by decide⟩
def site8955012 : Site := ⟨8955012,[217, 68, 36, 4],packetOf [217, 68, 36, 4],by ax86_decode,by decide⟩
def site8955016 : Site := ⟨8955016,[217, 192],packetOf [217, 192],by ax86_decode,by decide⟩
def site8955018 : Site := ⟨8955018,[222, 202],packetOf [222, 202],by ax86_decode,by decide⟩
def site8955020 : Site := ⟨8955020,[217, 201],packetOf [217, 201],by ax86_decode,by decide⟩
def site8955022 : Site := ⟨8955022,[217, 24],packetOf [217, 24],by ax86_decode,by decide⟩
def site8955024 : Site := ⟨8955024,[217, 64, 4],packetOf [217, 64, 4],by ax86_decode,by decide⟩
def site8955027 : Site := ⟨8955027,[216, 201],packetOf [216, 201],by ax86_decode,by decide⟩
def site8955029 : Site := ⟨8955029,[217, 88, 4],packetOf [217, 88, 4],by ax86_decode,by decide⟩
def site8955032 : Site := ⟨8955032,[216, 72, 8],packetOf [216, 72, 8],by ax86_decode,by decide⟩
def site8955035 : Site := ⟨8955035,[217, 88, 8],packetOf [217, 88, 8],by ax86_decode,by decide⟩
def site8955038 : Site := ⟨8955038,[194, 4, 0],packetOf [194, 4, 0],by ax86_decode,by decide⟩
def graph : Graph := fun pc => [site8955008,site8955010,site8955012,site8955016,site8955018,site8955020,site8955022,site8955024,site8955027,site8955029,site8955032,site8955035,site8955038].find? (fun s => s.pc == pc)
def plan := unfoldCFG graph 13 8955008
end Ax86.Generated
