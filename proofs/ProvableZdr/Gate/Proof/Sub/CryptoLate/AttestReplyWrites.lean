import ProvableZdr.Gate.Proof.Sub.CryptoLate.AttestCopyout
import ProvableZdr.Gate.Contracts.Receive.AttestIoctlReturnState

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire

/-- The backing supplied to syscall resume is the result of the response and
header writes made by this accepted ioctl step. -/
theorem attest_reply_writes {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (nr : c.nr = 16) (trace : AttestIoctlHistory h s) :
    ∃ sp, s.external.space? ⟨0⟩ = some sp ∧ ∃ req : List UInt8, req.length = 143 ∧
      ∃ (b : BackingStore) (v : BitVec 64), ReplyWrites sp s.external.backing b ∧
        let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push req, backing := b}
        ∃ q : KernelData.PendingSyscall k pid1, u = Engine.resumeSyscall {s with external := k} q
          (Engine.returnFromSyscall q.entry v) := by
  obtain ⟨answers,rfl,submitted⟩ := Receive.attest_history_submitted_driver edge nr trace
  obtain ⟨p,pending,num,cmd,addr,raw⟩ := trace.pending
  obtain ⟨t,sp,found,vm,cur,full⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory ProvableZdr.Gate.Contracts.Wire.request_page)
      edge.inv p.selected
  obtain ⟨req,read,len,_⟩ := (privconst% ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory ProvableZdr.Gate.Contracts.Wire.gathered)
    found vm 0x447bb0 143 full
  have input (rest : List Answer) : (readUserBytes 0x447bb0 143).run
      ⟨s.external,.ok :: rest,[],some [],Engine.cpuInfo P⟩ = .ok (some req,⟨s.external,rest,[],some [],Engine.cpuInfo P⟩) :=
    ioctl_copy_input cur (by decide) (by decide) full read
  obtain ⟨v,b,ran⟩ := submitted req raw input
  have vm0 : s.external.space? ⟨0⟩ = some sp := (edge.inv.endpoint.refined.machine.images.taskSpace t found) ▸ vm
  have packets := attest_driver_writes edge.inv p.selected sp vm0 req answers raw input
  rw [ran] at packets
  have writes : ReplyWrites sp s.external.backing b := by
    cases packets with | accepted _ _ valid => exact valid
  let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push req,backing := b}
  obtain ⟨table,lookup,fd,descriptor,device,opened⟩ := attest_nsm_descriptor_projection edge.machine.fds _ p num rfl
  have task : s.external.currentTask?.isSome = true := by
    simpa only [KernelData.currentTask?,p.selected,Option.bind_some] using p.present
  have complete := attestation_dispatch (final := k) fd lookup descriptor device opened cmd (addr ▸ ran)
    (by exact ⟨edge.inv.endpoint.noKvm.files,edge.inv.endpoint.noKvm.vms⟩) task
  obtain ⟨q,same,_⟩ := returning_reply_state pending (edge.inv.endpoint.pid1Process.seccomp p) (num ▸ complete) rfl
    (fun t seen => ⟨edge.inv.endpoint.pid1Quiet.not_pending seen,(edge.machine.pid1.settled t seen).notify⟩) edge.step
  exact ⟨sp,vm0,req,len,b,v,writes,q,same⟩

end ProvableZdr.Gate.Proof.Sub.CryptoLate
