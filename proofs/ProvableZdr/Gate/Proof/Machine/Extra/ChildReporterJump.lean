import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionJump

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs CallSetup

def statusLoadPredecessors : List Nat := [0x405d41,0x405d46,0x405d8e,0x405d93,0x405d98,0x405dac,0x405dae]

structure ReporterJump (addr : BitVec 64) where
  form : JumpForm
  checked : form.check addr = true := by decide +kernel
  taken : (form.target addr).toNat ∈ failPcs := by decide +kernel
  fall : form.conditional = true → (addr + BitVec.ofNat 64 form.length).toNat ∈ failPcs := by decide +kernel
  notFd : (form.target addr).toNat ∉ reporterFdPcs := by decide +kernel
  fallClean : form.conditional = true → (addr + BitVec.ofNat 64 form.length).toNat ∉ reporterFdPcs ∧
    (addr + BitVec.ofNat 64 form.length).toNat ≠ 0x405db1 := by decide +kernel
  loadSource : (form.target addr).toNat = 0x405db1 → addr.toNat ∈ statusLoadPredecessors := by decide +kernel

noncomputable def reporterJump? : (addr : BitVec 64) → Option (ReporterJump addr)
  | 0x405d41 => some {form := .jmp8 0x6e}
  | 0x405d46 => some {form := .jmp8 0x69}
  | 0x405d8e => some {form := .jmp8 0x21}
  | 0x405d93 => some {form := .jmp8 0x1c}
  | 0x405d98 => some {form := .jmp8 0x17}
  | 0x405dac => some {form := .jmp8 0x03}
  | 0x405dd6 => some {form := .jcc8 5 0x18}
  | 0x405de5 => some {form := .jmp8 0xf9}
  | 0x405df5 => some {form := .jmp8 0xf9}
  | _ => none

/-- Follow each failure-stub jump, the write-result JNE and the two
backward jumps in the exit/pause loops. -/
theorem reporter_jump_step {s : KernelState} {tid p j addr} (site : ReporterJump addr)
    (held : Holds rules tid p (.reporter j) s) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (status : addr.toNat ∈ statusLoadPredecessors → (s.regValue .rbx).toNat = 0x44e040 ∧
      taskBytes s tid 0x451094 (leBytes 4 p.statusFd)) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      u.external = s.external ∧ u.RIP = (if jumpTaken s site.form then site.form.target addr
        else addr + BitVec.ofNat 64 site.form.length) ∧ u.RIP.toNat ∈ failPcs ∧
      Holds rules tid p (.reporter j) u ∧ ReporterFd u tid p := by
  obtain ⟨u,run,next,frame,regs,rip⟩ := region_jump site.form ref user image i ready pc site.checked
  have row : u.RIP.toNat ∈ failPcs ∧ u.RIP.toNat ∉ reporterFdPcs ∧
      (u.RIP.toNat = 0x405db1 → addr.toNat ∈ statusLoadPredecessors) := by
    rw [rip]
    cases take : jumpTaken s site.form with
    | true => exact ⟨site.taken,site.notFd,site.loadSource⟩
    | false =>
      have cond : site.form.conditional = true := by cases f : site.form <;> simp_all [jumpTaken,JumpForm.conditional]
      exact ⟨site.fall cond,(site.fallClean cond).1,fun bad => ((site.fallClean cond).2 bad).elim⟩
  refine ⟨u,run,next,frame,rip,row.1,reporter_body_target held.2.1 ref frame row.1 ?_,?_⟩
  · intro atLoad
    obtain ⟨bx,word⟩ := status (row.2.2 atLoad)
    exact ⟨(congrArg BitVec.toNat (regs 3)).trans bx,by simpa only [taskBytes,taskByte,frame] using word⟩
  · intro r hr mem
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    exact (row.2.1 mem).elim

end ProvableZdr.Gate.Proof.Extra.ChildTrack
