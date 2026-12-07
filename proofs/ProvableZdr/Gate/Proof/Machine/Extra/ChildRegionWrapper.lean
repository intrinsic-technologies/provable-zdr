import ProvableZdr.Gate.Proof.Machine.Extra.ChildWrapper
import ProvableZdr.Gate.Census.Rows.F400120
import ProvableZdr.Gate.Census.Rows.F400240
import ProvableZdr.Gate.Census.Rows.F4002a0
import ProvableZdr.Gate.Census.Rows.F4002c0
import ProvableZdr.Gate.Census.Rows.F400160
import ProvableZdr.Gate.Census.Rows.F400350
import ProvableZdr.Gate.Census.Rows.F4001a0

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census CallSetup

inductive WrapperRegion | post | reporter

def WrapperRegion.body : WrapperRegion → List Nat | .post => postPcs | .reporter => failPcs
def WrapperRegion.wrappers : WrapperRegion → List Wrapper | .post => postWrappers | .reporter => failWrappers
def WrapperRegion.phase (j : Fin 4) : WrapperRegion → Phase | .post => .setup 3 | .reporter => .reporter j

inductive ChildService | gid | uid | limit | exec | write | exitGroup | pause deriving DecidableEq

def childServices : List ChildService := [.gid,.uid,.limit,.exec,.write,.exitGroup,.pause]

theorem ChildService.listed (svc : ChildService) : svc ∈ childServices := by
  cases svc <;> decide +kernel

def ChildService.region : ChildService → WrapperRegion
  | .gid | .uid | .limit | .exec => .post
  | .write | .exitGroup | .pause => .reporter

def ChildService.wrapper : ChildService → Wrapper
  | .gid => postWrappers[0] | .uid => postWrappers[1] | .limit => postWrappers[2] | .exec => postWrappers[3]
  | .write => failWrappers[0] | .exitGroup => failWrappers[1] | .pause => failWrappers[2]

theorem ChildService.member (svc : ChildService) : svc.wrapper ∈ svc.region.wrappers := by
  cases svc <;> simp [ChildService.region,ChildService.wrapper,WrapperRegion.wrappers,postWrappers,failWrappers]

/-- RAX is checked at the wrapper's live SYSCALL and its pending return
point. The live RET has received a result from the kernel. -/
def ServiceNumber (s : KernelState) (tid : Tid) (svc : ChildService) : Prop :=
  ∀ r, taskResume? s tid = some r →
    ((r.pending = false ∧ r.pc = svc.wrapper.sys) ∨ (r.pending = true ∧ r.pc = svc.wrapper.sys + 2)) →
    (r.ctx.get .rax).toNat = svc.wrapper.nr

def ServiceNumbers (s : KernelState) (tid : Tid) : Prop := ∀ svc, ServiceNumber s tid svc

/-- Physical return bytes at an executing wrapper instruction. The source
phase already contains a continuation even after the child was descheduled. -/
theorem wrapper_return_word {s : KernelState} {tid p j} {addr : Nat} (family : WrapperRegion)
    (held : Holds rules tid p (family.phase j) s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = addr) (outside : addr ∉ family.body)
    (noArm : ∀ row ∈ armRows, row.1 ≠ addr) :
    ∃ ret ∈ family.body, taskBytes s tid (s.regValue .rsp).toNat (leBytes 8 ret) := by
  have region : InRegion s tid family.body family.wrappers (live s) := by
    cases family with
    | reporter => exact held.1.1.1 _ (resume_live ref)
    | post =>
      rcases held.1.1 _ (resume_live ref) with ⟨_,row,mem,hit,_⟩ | ⟨bad,_⟩ | ⟨_,post⟩
      · exact (noArm row mem (hit.trans pc)).elim
      · cases bad
      · exact post
  rcases region with ⟨_,mem⟩ | ⟨_,_,ret,member,bytes,_⟩
  · exact (outside (pc ▸ mem)).elim
  · exact ⟨ret,member,bytes⟩

/-- Reassemble the descriptor and reporter obligations while the selected
child remains in its wrapper region and the kernel tables are framed. -/
theorem wrapper_target (family : WrapperRegion) {s u : KernelState} {tid p j backing}
    (held : Holds rules tid p (family.phase j) s) (ref : KernelData.UserExecution s.external tid)
    (frame : u.external = {s.external with backing := backing})
    (region : ∀ r, taskResume? u tid = some r → InRegion u tid family.body family.wrappers r)
    (away : u.RIP.toNat ≠ 0x405db1) : Holds rules tid p (family.phase j) u := by
  cases family with
  | post =>
    exact ⟨⟨fun r hr => .inr (.inr ⟨rfl,region r hr⟩),fun _ => unblocked_frame ref frame⟩,
      setup_frame held.2 ref frame (fun r hr => .inr (.inr (.inl ⟨rfl,region r hr⟩)))⟩
  | reporter =>
    have load : ReporterLoad u tid p := by
      intro r hr _ hit
      cases Option.some.inj ((live_frame ref frame).symm.trans hr)
      exact (away hit).elim
    exact ⟨⟨⟨region,load⟩,fun _ => unblocked_frame ref frame⟩,setup_frame held.2.1 ref frame
      (fun r hr => .inr (.inr (.inr (region r hr)))),load⟩

structure WrapperLine (addr : Nat) where
  svc : ChildService
  row : FastEffectSite
  pc : row.pc.toNat = addr := by rfl
  next : BitVec 64 := row.pc + BitVec.ofNat 64 row.bytes.length
  fall : ∀ m, (row.effect m).rip = next := by intro; rfl
  noLoad : next.toNat ≠ 0x405db1 := by decide +kernel
  inside : next.toNat ∈ svc.wrapper.pcs := by decide +kernel
  source : addr ∈ svc.wrapper.pcs := by decide +kernel
  outside : addr ∉ svc.region.body := by decide +kernel
  noArm : ∀ r ∈ armRows, r.1 ≠ addr := by decide +kernel
  guard : ∀ m, m.RIP = row.pc → row.pre m := by intro _ h; exact h
  external : ∀ (m s : KernelState), (applyWrites s (row.effect m).writes).external = s.external := by intros; rfl
  fixed : ∀ m, (row.effect m).components = (row.effect default).components := by intro; rfl
  stack : Component.reg 4 ∉ (row.effect default).components := by decide +kernel
  fd : next.toNat ∈ reporterFdPcs → addr ∈ reporterFdPcs ∧ Component.reg 7 ∉ (row.effect default).components := by decide +kernel
  rbp : Component.reg 5 ∉ (row.effect default).components := by decide +kernel
  writeArgs : svc = .write → ∀ r ∈ ([7,6,2] : List (BitVec 5)), Component.reg r ∉ (row.effect default).components := by decide +kernel
  uniqueSys : ∀ k ∈ childServices, next.toNat = k.wrapper.sys → k = svc := by decide +kernel
  number : ∀ (s u : KernelState) (i : StepInputs), next.toNat = svc.wrapper.sys → (row.effect (attemptState s i.bits)).Holds s u →
    (u.regValue .rax).toNat = svc.wrapper.nr := by
    intro s u i pc eff
    first | contradiction | exact congrArg BitVec.toNat eff.writes

noncomputable def wrapperLine? : (addr : Nat) → Option (WrapperLine addr)
  | 0x4002c0 => some {svc := .gid, row := locatedSite F4002c0.row4002c0}
  | 0x4002c3 => some {svc := .gid, row := locatedSite F4002c0.row4002c3}
  | 0x4002c6 => some {svc := .gid, row := locatedSite F4002c0.row4002c6}
  | 0x4002c9 => some {svc := .gid, row := locatedSite F4002c0.row4002c9}
  | 0x4002a0 => some {svc := .uid, row := locatedSite F4002a0.row4002a0}
  | 0x4002a3 => some {svc := .uid, row := locatedSite F4002a0.row4002a3}
  | 0x4002a6 => some {svc := .uid, row := locatedSite F4002a0.row4002a6}
  | 0x4002a9 => some {svc := .uid, row := locatedSite F4002a0.row4002a9}
  | 0x400120 => some {svc := .limit, row := locatedSite F400120.row400120}
  | 0x400123 => some {svc := .limit, row := locatedSite F400120.row400123}
  | 0x400126 => some {svc := .limit, row := locatedSite F400120.row400126}
  | 0x400128 => some {svc := .limit, row := locatedSite F400120.row400128}
  | 0x40012b => some {svc := .limit, row := locatedSite F400120.row40012b}
  | 0x40012e => some {svc := .limit, row := locatedSite F400120.row40012e}
  | 0x400131 => some {svc := .limit, row := locatedSite F400120.row400131}
  | 0x400240 => some {svc := .exec, row := locatedSite F400240.row400240}
  | 0x400247 => some {svc := .exec, row := locatedSite F400240.row400247}
  | 0x40024a => some {svc := .exec, row := locatedSite F400240.row40024a}
  | 0x40024d => some {svc := .exec, row := locatedSite F400240.row40024d}
  | 0x400250 => some {svc := .exec, row := locatedSite F400240.row400250}
  | 0x400160 => some {svc := .write, row := locatedSite F400160.row400160}
  | 0x400163 => some {svc := .write, row := locatedSite F400160.row400163}
  | 0x400166 => some {svc := .write, row := locatedSite F400160.row400166}
  | 0x400169 => some {svc := .write, row := locatedSite F400160.row400169}
  | 0x400350 => some {svc := .exitGroup, row := locatedSite F400350.row400350}
  | 0x400355 => some {svc := .exitGroup, row := locatedSite F400350.row400355}
  | 0x400357 => some {svc := .exitGroup, row := locatedSite F400350.row400357}
  | 0x400359 => some {svc := .exitGroup, row := locatedSite F400350.row400359}
  | 0x40035c => some {svc := .exitGroup, row := locatedSite F400350.row40035c}
  | 0x40035f => some {svc := .exitGroup, row := locatedSite F400350.row40035f}
  | 0x400362 => some {svc := .exitGroup, row := locatedSite F400350.row400362}
  | 0x4001a0 => some {svc := .pause, row := locatedSite F4001a0.row4001a0}
  | 0x4001a2 => some {svc := .pause, row := locatedSite F4001a0.row4001a2}
  | 0x4001a4 => some {svc := .pause, row := locatedSite F4001a0.row4001a4}
  | 0x4001a6 => some {svc := .pause, row := locatedSite F4001a0.row4001a6}
  | 0x4001a9 => some {svc := .pause, row := locatedSite F4001a0.row4001a9}
  | 0x4001ac => some {svc := .pause, row := locatedSite F4001a0.row4001ac}
  | 0x4001af => some {svc := .pause, row := locatedSite F4001a0.row4001af}
  | _ => none

theorem wrapper_line_coverage : ∀ svc ∈ childServices, ∀ addr ∈ svc.wrapper.pcs,
    addr = svc.wrapper.sys ∨ addr = svc.wrapper.sys + 2 ∨
      (wrapperLine? addr).map (·.svc) = some svc := by decide +kernel

/-- All ordinary wrapper instructions leave the continuation on the same
physical stack and establish the syscall number when the next PC is SYSCALL. -/
theorem wrapper_line_step {s : KernelState} {tid p j addr} (site : WrapperLine addr)
    (held : Holds rules tid p (site.svc.region.phase j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP.toNat = addr)
    (fdSource : site.next.toNat ∈ reporterFdPcs → ReporterFd s tid p) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      u.RIP = site.next ∧ u.external = s.external ∧ (site.row.effect (attemptState s i.bits)).Holds s u ∧
      (site.svc = .write → ∀ r ∈ ([7,6,2] : List (BitVec 5)), u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      Holds rules tid p (site.svc.region.phase j) u ∧
      ServiceNumbers u tid ∧ ReporterFd u tid p := by
  obtain ⟨ret,member,bytes⟩ := wrapper_return_word site.svc.region held ref pc site.outside site.noArm
  have hit := BitVec.toNat_inj.mp (pc.trans site.pc.symm)
  obtain ⟨u,run,next,eff,mem⟩ := census_run site.row ref user image i ready hit (site.guard _ hit)
  have rip := eff.rip.trans (site.fall _)
  have frame := mem.trans (site.external _ _)
  have sp : u.regValue .rsp = s.regValue .rsp := eff.agrees.agree (.reg 4) (by rw [site.fixed]; exact site.stack) rfl
  refine ⟨u,run,next,rip,frame,eff,?_,?_,?_,?_⟩
  · intro write r mem
    exact eff.agrees.agree (.reg r) (by rw [site.fixed]; exact site.writeArgs write r mem) rfl
  · apply wrapper_target site.svc.region held ref frame _ (by rw [rip]; exact site.noLoad)
    intro r hr
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    refine .inr ⟨site.svc.wrapper,site.svc.member,ret,member,?_,.inl ⟨rfl,?_⟩⟩
    · change taskBytes u tid (u.regValue .rsp).toNat _
      simpa only [taskBytes,taskByte,sp,frame] using bytes
    · change u.RIP.toNat ∈ _
      rw [rip]
      exact site.inside
  · intro k r hr atSys
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    rcases atSys with ⟨_,addr⟩ | ⟨bad,_⟩
    · have target := (congrArg BitVec.toNat rip).symm.trans addr
      cases site.uniqueSys k k.listed target
      exact site.number s u i target eff
    · cases bad
  · intro r hr dest
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    change u.RIP.toNat ∈ reporterFdPcs at dest
    rw [rip] at dest
    obtain ⟨atSrc,unchanged⟩ := site.fd dest
    have old := fdSource dest _ (resume_live ref) (by change s.RIP.toNat ∈ reporterFdPcs; rw [pc]; exact atSrc)
    have keep : u.regValue .rdi = s.regValue .rdi := eff.agrees.agree (.reg 7) (by rw [site.fixed]; exact unchanged) rfl
    exact (congrArg BitVec.toNat keep).trans old

end ProvableZdr.Gate.Proof.Extra.ChildTrack
