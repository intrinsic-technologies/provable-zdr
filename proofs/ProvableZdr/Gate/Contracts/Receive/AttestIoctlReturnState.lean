import ProvableZdr.Gate.Contracts.Receive.AttestSubmittedDriver

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire

/-- The logged request is the 143-byte input resident in the PID 1 BSS.
The output copies and syscall completion leave every other process and
address space in place, even on a short-copy answer. -/
theorem attest_ioctl_return_state {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (nr : c.nr = 16) (trace : AttestIoctlHistory h s) :
    ∃ answers, d = .reply answers ∧ ∃ request : List UInt8, request.length = 143 ∧
      ∃ b : BackingStore, ∃ value : BitVec 64,
        let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request,backing := b}
        ∃ q : KernelData.PendingSyscall k pid1, u = Engine.resumeSyscall {s with external := k} q
          (Engine.returnFromSyscall q.entry value) := by
  obtain ⟨answers,rfl,submitted⟩ := attest_history_submitted_driver edge nr trace
  obtain ⟨p,pending,num,cmd,addr,raw⟩ := trace.pending
  obtain ⟨t,sp,found,vm,cur,full⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory ProvableZdr.Gate.Contracts.Wire.request_page)
      edge.inv p.selected
  obtain ⟨req,read,len,_⟩ := (privconst% ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory ProvableZdr.Gate.Contracts.Wire.gathered)
    found vm 0x447bb0 143 full
  obtain ⟨v,b,ran⟩ := submitted req raw (fun _ => ioctl_copy_input cur (by decide) (by decide) full read)
  let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push req,backing := b}
  obtain ⟨table,lookup,fd,descriptor,device,opened⟩ := attest_nsm_descriptor_projection edge.machine.fds _ p num rfl
  have task : s.external.currentTask?.isSome = true := by
    simpa only [KernelData.currentTask?,p.selected,Option.bind_some] using p.present
  have complete := attestation_dispatch (final := k) fd lookup descriptor device opened cmd (addr ▸ ran)
    (by exact ⟨edge.inv.endpoint.noKvm.files,edge.inv.endpoint.noKvm.vms⟩) task
  obtain ⟨q,same,_⟩ := returning_reply_state pending (edge.inv.endpoint.pid1Process.seccomp p) (num ▸ complete) rfl
    (fun t seen => ⟨edge.inv.endpoint.pid1Quiet.not_pending seen,(edge.machine.pid1.settled t seen).notify⟩) edge.step
  exact ⟨answers,rfl,req,len,b,v,q,same⟩

/-- The two unmapped low pages still read as absent after an emitting ATTEST
ioctl. Only the stored raw-header history is needed for this machine cut. -/
theorem attest_ioctl_low_pages {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (nr : c.nr = 16) (trace : AttestIoctlHistory h s) :
    ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none := by
  obtain ⟨_,_,req,_,b,v,q,rfl⟩ := attest_ioctl_return_state edge nr trace
  let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push req,backing := b}
  let cpu := Engine.resumeSyscall {s with external := k} q (Engine.returnFromSyscall q.entry v)
  have found : cpu.external.task? pid1 = some {q.task with phase := .user} := by
    simp [cpu,Engine.resumeSyscall,task?_setTask]
  let copied := {s with external := {s.external with backing := b}}
  have old : copied.external.task? pid1 = some q.task := Option.get_mem q.present
  intro a lo hi
  have low : Control.gateByte copied a = none :=
    Control.gateByte_none_of_backing (s := s) (u := copied) (backing := b) rfl (edge.inv.endpoint.memory.lowPagesClear a lo hi)
  change Control.gateByte cpu a = none
  unfold Control.gateByte at low ⊢
  rw [old] at low
  rw [found]
  have vm : cpu.external.space? q.task.space = copied.external.space? q.task.space := rfl
  have store : cpu.external.backing = copied.external.backing := rfl
  simpa only [Option.bind_eq_bind,Option.bind_some,vm,store] using low

end ProvableZdr.Gate.Proof.Receive
