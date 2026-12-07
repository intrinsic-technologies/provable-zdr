import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOperandControl

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

theorem wrapper_rows {s u tid i es addr line} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (old : OperandRows s tid)
    (pc : s.RIP.toNat = addr) (found : wrapperLine? addr = some line)
    (step : Engine.step P s (.run i) = .next u es) : OperandRows u tid := by
  have atSite := BitVec.toNat_inj.mp (pc.trans line.pc.symm)
  obtain ⟨_,ran,_,eff,written⟩ := census_run line.row ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) atSite (line.guard _ atSite)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have next := eff.rip.trans (line.fall _)
  have same := written.trans (line.external _ _)
  intro r hr
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  by_cases active : line.next.toNat ∈ firstPcs ++ secondPcs ++ packetPcs
  · have lookup : ∀ k ∈ childServices, ∀ a ∈ k.wrapper.pcs, a ∈ firstPcs ++ secondPcs ++ packetPcs →
        (k = credentialService .group ∨ k = credentialService .user) := by decide +kernel
    have inPacket : s.RIP.toNat ∈ packetPcs := by
      rw [pc]
      rcases lookup _ line.svc.listed _ line.inside active with g | u
      · have pos := g ▸ line.source
        exact List.mem_append_left _ (List.mem_append_right _ pos)
      · have pos := u ▸ line.source
        exact List.mem_append_right _ pos
    have ready := (old _ (resume_live ref)).packet inPacket
    rcases lookup _ line.svc.listed _ line.inside active with g | u
    · exact .full (wrapper_args .group path ref pc found g ready step)
    · exact .full (wrapper_args .user path ref pc found u ready step)
  · apply OperandRow.inactive
    change u.RIP.toNat ∉ _
    rw [next]
    exact active

theorem issue_rows {s u tid p j i es} (svc : ChildService) (held : Holds rules tid p (svc.region.phase j) s)
    (path : PathState s tid) (ref : KernelData.UserExecution s.external tid) (facts : PreExecRunFacts s tid p)
    (old : OperandRows s tid) (pc : s.RIP.toNat = svc.wrapper.sys)
    (step : Engine.step P s (.run i) = .next u es) : OperandRows u tid := by
  obtain ⟨ran,_,_,_,_,regs,_⟩ := service_issue svc held facts.serviceNumbers facts.reporterFd facts.reporterReturn
    ref (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i)
    (path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2 pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  let en := Syscall.entryOf (attemptState s i.bits)
  let u := Syscall.pending s tid ref.task i.bits
  have found : u.external.task? tid = some {ref.task with phase := .syscall en} := by
    simp [u,en,Syscall.pending,Syscall.entryOf,task?_setTask]
  have view : taskResume? u tid = some (entryView en) := by simp [taskResume?,found,entryView]
  have rip : (entryView en).pc = svc.wrapper.sys + 2 := by
    change en.returnPoint.rip.toNat = _
    unfold en
    rw [Syscall.entryOf_returnPoint]
    change (BitVec.add s.RIP 2).toNat = _
    have loc : s.RIP = BitVec.ofNat 64 svc.wrapper.sys := BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))
    rw [loc]; cases svc <;> rfl
  intro r hr
  cases Option.some.inj (view.symm.trans hr)
  by_cases active : svc.wrapper.sys + 2 ∈ firstPcs ++ secondPcs ++ packetPcs
  · have before : svc.wrapper.sys ∈ packetPcs := (by cases svc <;> decide +kernel :
        svc.wrapper.sys + 2 ∈ firstPcs ++ secondPcs ++ packetPcs → svc.wrapper.sys ∈ packetPcs) active
    have args := (old _ (resume_live ref)).packet (by change s.RIP.toNat ∈ _; rw [pc]; exact before)
    have keep := regs _ view
    exact .full ⟨keep.1.trans args.1,keep.2.1.trans args.2.1,keep.2.2.trans args.2.2⟩
  · exact .inactive (rip ▸ active)

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
