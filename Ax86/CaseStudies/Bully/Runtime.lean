import Ax86.CaseStudies.Bully.Power
import Ax86.Verification.Certificate
namespace Ax86.CaseStudies.Bully.Velocity.Power
open X87 VC

def selector : EffectiveAddress := {displacement := 0x020eacc0}
def compareSite : Site :=
  ⟨0x85cb70,[0x83,0x3d,0xc0,0xac,0x0e,0x02,0],
    ⟨.linear (.memory (.cmpImm selector 0) 7),7⟩,by ax86_decode,by decide⟩
def jzSite : Site := ⟨0x85cb77,[0x74,0x32],⟨.branch 4 0x32,2⟩,by ax86_decode,by decide⟩
theorem gate_encoding : EncodedSequence (compareSite.bytes ++ jzSite.bytes)
    [compareSite.packet,jzSite.packet] :=
  .integer (.cmpAbsolute8 0xc0 0xac 0x0e 2 0) (.integer (.jz 0x32) .nil)

def route (v : Word32) : Address := if v == 0 then 0x85cbab else 0x85cb79
def dispatchPlan := Plan.line compareSite (.node jzSite (fun _ => .done))

structure RuntimeInput (m : Memory) (v : Word32) : Prop where
  code : BytesAt m 0x85cb70 compareSite.bytes
  branch : BytesAt m 0x85cb77 jzSite.bytes
  value : m.read32 0x020eacc0 = some v

theorem dispatch_vc {s : State} {v} (ip : s.eip = 0x85cb70) (h : RuntimeInput s.memory v) :
    generate dispatchPlan (fun t => t = {s with flags := subFlags v 0, eip := route v}) s := by
  refine node (i := compareSite) ⟨ip,h.code⟩ ?_
  intro c
  let t : State := {s with flags := subFlags v 0,eip := 0x85cb77}
  refine ⟨t,?_,?_⟩
  · simp [dispatch,compareSite,step,executeMemory,selector,EffectiveAddress.eval,prepare,
      ip,t]; rw [show s.memory.read32 34516160#32 = some v from h.value]; rfl
  have cond : condition t.flags 4 = some (v == 0) := by
    change (some (v - 0 == 0) : Option Bool).bind (fun b => some (b != false)) = _
    simp
  refine VC.branch (i := jzSite) (cc := 4) (d := 0x32) (n := 2)
    rfl ⟨rfl,h.branch⟩ cond ?_
  intro u
  change {prepare t u with eip := if v == 0 then advanceIP t 2 + 0x32 else advanceIP t 2} = _
  cases u <;> unfold route <;> cases v == 0 <;> rfl

theorem runtime_entry {b s dt p m v} (call : Call b s dt p m) (env : RuntimeInput m v) :
    ∃ t, runFuel 5 s = .ok t ∧ t.eip = route v ∧ t.memory = m ∧
      t.fpu.st 0 = some (loaded32 dt) ∧ t.fpu.st 1 = some (coeff b) ∧
      t.memory.read32 (t.regs.read .esp) = some (pc b+17) := by
  obtain ⟨t,r,i,a,c,d,mem⟩ := power_call_memory call
  subst m
  obtain ⟨sites,u,path,eq⟩ := coverage (dispatch_vc i env) (fun _ => none)
  have len : sites.length = 2 := by
    cases path with
    | step _ _ _ x => cases x with
      | step _ _ _ y => cases y; rfl
  have rr := path.retires
  rw [len,replay_plain,eq] at rr
  exact ⟨_,joinRun r rr,rfl,rfl,a,c,d⟩

#print axioms runtime_entry
end Ax86.CaseStudies.Bully.Velocity.Power
