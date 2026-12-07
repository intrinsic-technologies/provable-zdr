import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census

def LimitCall.lea : LimitCall → Nat
  | .stack => 0x404513 | .core => 0x404546 | .nofile => 0x404579 | .addressSpace => 0x4045ae | .data => 0x4045e3

def LimitCall.loadId : LimitCall → Nat
  | .stack => 0x40451b | .core => 0x40454e | .nofile => 0x404581 | .addressSpace => 0x4045b6 | .data => 0x4045eb

private noncomputable def leaSite (c : LimitCall) : PostBodySite c.lea :=
  (postBody? c.lea).get (by cases c <;> rfl)

private noncomputable def idSite (c : LimitCall) : PostBodySite c.loadId :=
  (postBody? c.loadId).get (by cases c <;> rfl)

/-- The five LEAs take the address of the two limit words in the release's
stack frame. RSP and the address space remain available to the next MOV. -/
theorem limit_pair_lea {s : KernelState} {tid p} (c : LimitCall) (held : Holds rules tid p (.setup 3) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (pc : s.RIP.toNat = c.lea) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ Holds rules tid p (.setup 3) u ∧
      u.RIP.toNat = c.loadId ∧ u.external = s.external ∧ u.regValue .rsp = s.regValue .rsp ∧ u.regValue .rsi = s.regValue .rsp + 0x1e0 := by
  let site := leaSite c
  obtain ⟨u,run,_,rip,eff,mem,target⟩ := post_body_step site held ref user image i ready pc (by cases c <;> trivial)
  refine ⟨u,run,target,?_,?_,?_,?_⟩
  · rw [rip]; cases c <;> rfl
  · exact mem.trans (by cases c <;> rfl)
  · exact eff.agrees.agree (.reg 4) (by cases c <;> change Component.reg 4 ∉ [Component.reg 6,.rip] <;> decide +kernel) rfl
  · cases c <;> exact eff.writes

/-- The MOV immediately before each of the five CALLs installs that
invocation's resource number while preserving the pair pointer. -/
theorem limit_resource_mov {s : KernelState} {tid p} (c : LimitCall) (held : Holds rules tid p (.setup 3) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (pc : s.RIP.toNat = c.loadId) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ Holds rules tid p (.setup 3) u ∧
      u.RIP = c.pc ∧ u.external = s.external ∧ u.regValue .rdi = c.resource ∧ u.regValue .rsi = s.regValue .rsi := by
  let site := idSite c
  obtain ⟨u,run,_,rip,eff,mem,target⟩ := post_body_step site held ref user image i ready pc (by cases c <;> trivial)
  refine ⟨u,run,target,?_,?_,?_,?_⟩
  · exact rip.trans (by cases c <;> rfl)
  · exact mem.trans (by cases c <;> rfl)
  · cases c <;> exact eff.writes
  · exact eff.agrees.agree (.reg 6) (by
    rw [show (site.row.effect (attemptState s i.bits)).components = (site.row.effect default).components by cases c <;> rfl]
    cases c <;> decide +kernel) rfl

end ProvableZdr.Gate.Proof.Extra.ChildTrack
