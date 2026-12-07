import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.AcceptedReply
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplyBytes
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.EntryWire
import ProvableZdr.Gate.Contracts.Wire.AttestResponseMemory

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs Contracts.Wire CallSetup

private theorem measuredHeader {h s w} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some p)
    (nr : Engine.syscallNumber p.entry.context = 16) : AttestIoctlHistory h s := by
  obtain ⟨pre,load,tail,cut,mark,recover⟩ := Receive.attest_pending_ioctl_header
    Pid1Entries.mainStackPremises.coverage Pid1Entries.mainStackPremises.machine GateContract.savedEntryIssue
    inv p pending nr
  obtain ⟨v,before⟩ := Sub.Kept.inv_split inv cut
  obtain ⟨_,_,active,pc⟩ := parentInstruction_source mark
  obtain ⟨count,ptr⟩ := AttestWalk.attest_load_143 Sub.AttestIoctl.sessionAtEncoder before active pc
  exact recover count ptr

/-- Observe the same response whose bytes and length the successful kernel copy installed. -/
theorem replyObservation {h s w answers u es args} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,16,args,some 0⟩) :
    ∃ raw : ByteArray, raw.size ≤ 12288 ∧ (installed.nsm.observe ⟨s,.reply answers,u,es⟩).2 = [raw] ∧
      wordAt u 0x447a68 raw.size ∧ bytesAt u 0x44e040 raw ∧ es = [] := by
  obtain ⟨p,pending,number,regs,val⟩ := Contracts.Attempt.call_reply rfl call
  have num : Engine.syscallNumber p.entry.context = 16 := BitVec.toNat_inj.mp number.symm
  obtain ⟨q,qAt,_,cmd,address,raw⟩ := (measuredHeader inv p pending num).pending
  cases Option.some.inj (pending.symm.trans qAt)
  obtain ⟨t,sp,found,vm,current,full⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory ProvableZdr.Gate.Contracts.Wire.request_page) inv p.selected
  have base : s.external.space? ⟨0⟩ = some sp := inv.endpoint.refined.machine.images.taskSpace t found ▸ vm
  obtain ⟨req,read,len,_⟩ := (privconst% ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory ProvableZdr.Gate.Contracts.Wire.gathered)
    found vm 0x447bb0 143 full
  obtain ⟨response,b,size,rfl,copies,empty,ref,resumed⟩ := accepted_zero inv mi p pending num cmd address step
    val.symm base req raw (fun _ => ioctl_copy_input current (by decide) (by decide) full read)
  have before : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have after : u.external.task? pid1 = some {ref.task with phase := .user} := by
    rw [resumed]; simp [Engine.resumeSyscall,task?_setTask]
  have mapped : u.external.space? ref.task.space = some sp := by
    rw [resumed,inv.endpoint.refined.machine.images.taskSpace _ before]; exact base
  have back : u.external.backing = b := by rw [resumed]; rfl
  have pushed : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests.push req := by rw [resumed]; rfl
  obtain ⟨header,word,bytes⟩ := replyBytes inv base after mapped size (back ▸ copies)
  obtain ⟨table,lookup,fd,named,device,_⟩ := attest_nsm_descriptor_projection mi.fds _ p num rfl
  have old : s.external.task? pid1 = some p.task := Option.get_mem p.present
  have selected : s.external.current = some pid1 := p.selected
  have tab : s.external.fileTable? p.task.fileTable = some table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,selected,old,Option.bind_some] using lookup
  change args = Engine.syscallArguments p.entry.context at regs
  have opened : descriptorFile? s pid1 (args.arg1.setWidth 32).toNat =
      some fd.openFile := by
    simp only [regs,descriptorFile?,old,tab,← named,fd.descriptorPresent,fd.openFilePresent,Option.bind_eq_bind,Option.bind_some]
  have bsSize : (octets response).size = response.length := by simp [octets,ByteArray.size]
  have observed := attest_observed_response inv response size raw pushed call rfl (regs ▸ cmd) (regs ▸ address) opened device
    header (replyHeader_count size) (bsSize ▸ bytes)
  exact ⟨octets response,bsSize ▸ size,congrArg Prod.snd observed,word,bytes,empty⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
