import ProvableZdr.Gate.Proof.Sub.CryptoLate.AttestReplyWrites
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.ReturnControl

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire

private theorem BoundedWrite.read_after {sp old new addr limit x}
    (write : BoundedWrite sp old new addr limit) (separate : CryptoBridge.SeparateBacking sp)
    (after : addr + limit ≤ x) : sp.readByte? new .read x = sp.readByte? old .read x := by
  rcases write with rfl | ⟨bytes,bound,stored⟩
  · rfl
  have same : LinuxUserProofs.Memory.byte sp new x = LinuxUserProofs.Memory.byte sp old x := by
    apply VM.byte_writeBytes_other stored
    intro j small place atWrite atRead
    have eq := separate _ _ _ atWrite atRead
    omega
  unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location at same
  cases loc : sp.resolve x with
  | none => simp [AddressSpace.readByte?, loc]
  | some r =>
    rcases r with ⟨m,p,o⟩
    simp only [loc, Option.map_some] at same
    simp [AddressSpace.readByte?, loc, same]

/-- The response ends at the first key byte and the raw header ends below it.
Consequently even a partial copy leaves every byte at and above the key intact. -/
theorem attest_ioctl_keeps_key {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (nr : c.nr = 16) (j : Nat) : Control.gateByte u (0x451040+j) = Control.gateByte s (0x451040+j) := by
  have trace := Pid1Crypto.attest_header_of_operands Pid1Entries.mainStackPremises.coverage
    Pid1Entries.mainStackPremises.machine GateContract.savedEntryIssue
    (fun inv sel pc _ => AttestWalk.attest_load_143 Sub.AttestIoctl.sessionAtEncoder inv sel pc) edge nr
  obtain ⟨sp,root,req,_,b,v,⟨mid,body,header⟩,q,rfl⟩ := attest_reply_writes edge nr trace
  let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push req,backing := b}
  let cpu := Engine.resumeSyscall {s with external := k} q (Engine.returnFromSyscall q.entry v)
  have old : s.external.task? pid1 = some q.task := Option.get_mem q.present
  have found : cpu.external.task? pid1 = some {q.task with phase := .user} := by
    simp [cpu,Engine.resumeSyscall,task?_setTask]
  have vm : s.external.space? q.task.space = some sp :=
    (edge.inv.endpoint.refined.machine.images.taskSpace q.task old) ▸ root
  have vm' : cpu.external.space? q.task.space = some sp := vm
  have sep := edge.inv.endpoint.refined.machine.separateBacking _ root
  have keep := (header.read_after (x := 0x451040+j) sep (by omega)).trans (body.read_after sep (by omega))
  change Control.gateByte cpu _ = _
  unfold Control.gateByte
  simp only [old,found,Option.bind_eq_bind,Option.bind_some,vm,vm']
  change (if AddressSpace.isUserAddress _ then sp.readByte? b .read _ else none) = _
  rw [keep]

end ProvableZdr.Gate.Proof.Sub.CryptoLate
