import ProvableZdr.Gate.Proof.Sub.CryptoLate.AttestReplyKey
import ProvableZdr.Gate.Contracts.Launch.DeadlinesSite
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolWire

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire CallSetup

set_option maxRecDepth 8192 in
private theorem draw_buffer_end {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (nr : c.nr = 318) :
    c.args.arg1.toNat + (Getrandom.Arguments.decode c.args).count ≤ 0x451040 := by
  have issued : SavedEntryIssue := savedEntryIssue_of_machine reached_machineInv
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  obtain ⟨⟨answers, rfl⟩, _⟩ :=
    Receive.attest_draw_reply_active issued edge.inv edge.machine edge.step edge.call pid nr
  obtain ⟨p, pending, num, args, _⟩ := Contracts.Attempt.call_reply rfl edge.call
  revert p pending num args
  rw [pid]
  intro p pending num args
  have n318 : Engine.syscallNumber p.entry.context = 318 := BitVec.toNat_inj.mp (num.symm.trans nr)
  obtain ⟨pre, issue, tail, cut, mark, arg1, arg2, _⟩ :=
    Receive.attest_pending_draw_call Coverage.gateTransferCoverage_local reached_machineInv issued
      edge.inv p pending n318
  obtain ⟨v, src⟩ := edge.inv.prefix pre.length issue (by simp [cut])
  have snap : Invariant installed pre issue.before v := by simpa [cut] using src
  obtain ⟨i, choice, active, pc⟩ := parentInstruction_source mark
  have listed : (Census.Prov.gateTable (Machine.ThreadContext.capture issue.before).RIP.toNat).isSome := by
    change (Census.Prov.gateTable issue.before.RIP.toNat).isSome = true
    rw [pc]
    rfl
  have rdi := Census.Prov.drawArgument_of_table (snap.extra.pid1Frames.2.2.2.2.1 active listed) pc
  rw [args]
  simp only [Getrandom.Arguments.decode] at *
  rw [arg1, rdi]
  simp [arg2, Getrandom.Arguments.count]

private theorem draw_keeps_key {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c) (nr : c.nr = 318) (j : Nat) :
    Control.gateByte u (0x451040+j) = Control.gateByte s (0x451040+j) := by
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  obtain ⟨⟨answers,rfl⟩,_⟩ :=
    Receive.attest_draw_reply_active GateContract.savedEntryIssue edge.inv edge.machine edge.step edge.call pid nr
  obtain ⟨lo,hi⟩ := Sub.Port.attest_draw_buffer edge nr
  obtain ⟨p,pending,num,regs,_⟩ := Contracts.Attempt.call_reply rfl edge.call
  revert p pending num regs
  rw [pid]
  intro p pending num regs
  obtain ⟨out,ran,_⟩ := Files.pid1_dispatch edge.inv.endpoint.pid1Process edge.step edge.call pid
  rw [nr] at ran
  obtain ⟨ready,b,value,rfl,writes⟩ := Receive.attest_draw_dispatch_write edge.inv p.selected ran lo hi
  let k := {s.external with randomReady := ready,backing := b}
  have n318 : Engine.syscallNumber p.entry.context = 318 := BitVec.toNat_inj.mp (num.symm.trans nr)
  obtain ⟨q,same,_⟩ := returning_reply_state pending (edge.inv.endpoint.pid1Process.seccomp p)
    (r := {outcome := .returns value,kernel := k}) (by rw [n318,←regs]; exact ran) rfl
    (fun t seen => ⟨edge.inv.endpoint.pid1Quiet.not_pending seen,(edge.machine.pid1.settled t seen).notify⟩) edge.step
  have bound := draw_buffer_end edge nr
  have keep : Control.gateByte {s with external := k} (0x451040+j) = Control.gateByte s (0x451040+j) := by
    obtain ⟨t,found,_⟩ := edge.inv.endpoint.pid1Process.task
    rcases writes with same | ⟨sp,bytes,root,len,stored⟩
    · simp only [k,same]; rfl
    · have vm : s.external.space? t.space = some sp :=
        (edge.inv.endpoint.refined.machine.images.taskSpace t found) ▸ root
      have read := (Launch.writeBytes_frame_addr (x := 0x451040+j)
        (edge.inv.endpoint.refined.machine.separateBacking _ root) stored (by
          intro i hi
          change 0x451040+j ≠ c.args.arg1.toNat+i
          omega)).1
      unfold Control.gateByte
      change (do
        let t ← s.external.task? pid1
        let v ← s.external.space? t.space
        if AddressSpace.isUserAddress (0x451040+j) then v.readByte? b .read (0x451040+j) else none) = _
      simp only [found,bind,Option.bind,vm]
      split <;> first | exact read | rfl
  rw [same]
  let cpu := Engine.resumeSyscall {s with external := k} q (Engine.returnFromSyscall q.entry value)
  have old : k.task? pid1 = some q.task := Option.get_mem q.present
  have found : cpu.external.task? pid1 = some {q.task with phase := .user} := by
    simp [cpu,Engine.resumeSyscall,task?_setTask]
  change Control.gateByte cpu _ = _
  change Control.gateByte {s with external := k} _ = _ at keep
  rw [←keep]
  unfold Control.gateByte
  change ((cpu.external.task? pid1).bind _) = ((k.task? pid1).bind _)
  rw [found,old]
  rfl


/-- Both attestation syscalls leave the entire suffix beginning at the key intact. -/
theorem attest_reply_keeps_key {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (j : Nat) : Control.gateByte u (0x451040+j) = Control.gateByte s (0x451040+j) :=
  edge.number.elim (fun nr => attest_ioctl_keeps_key edge nr j) (fun nr => draw_keeps_key edge nr j)

/-- Retain any byte array witnessed at the key slot, including the empty array. -/
theorem attest_return_retains_bytes {h s w d u es c key} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (old : bytesAt s 0x451040 key) : bytesAt u 0x451040 key := by
  obtain ⟨t,found,_⟩ := edge.inv.endpoint.pid1Process.task
  have read := edge.inv.endpoint.refined.machine.images.gateBssReadable (addr := 0x451040) found
    (by decide) (by decide)
  exact ReadParts.bytesAt_keep old ⟨0x451040+0,by rw [attest_reply_keeps_key edge 0]; exact read⟩
    (fun j _ => attest_reply_keeps_key edge j)

end ProvableZdr.Gate.Proof.Sub.CryptoLate
