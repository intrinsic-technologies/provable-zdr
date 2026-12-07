import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.SendWait
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.WaitOrigin
import ProvableZdr.Gate.Contracts.Wire.ReadReply
import ProvableZdr.Gate.Proof.Machine.CallPolicyWriteOrigin

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Socket

private theorem blocked_current {s u : KernelState} {es} {r : Result} (how : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : r.kernel.current = some pid1 := by
  apply Classical.byContradiction
  intro off
  have ne := beq_eq_false_iff_ne.mpr off
  simp only [Engine.completeSyscall,Rseq.guardTransition,how,ne,Bool.and_false,Bool.false_eq_true,ite_false,
    bne,Bool.not_false,ite_true] at done_
  repeat' first | contradiction | split at done_

/-- A reply which leaves the one-byte writer blocked installed a scalar send from the issuing slot. -/
theorem heartbeat_write_issued : HeartbeatWaitIssued 1 := by
  rintro h s w answers u es task entry wait file opened id inv parts nr one ⟨c,pending,rfl⟩ slot live target step found phase
  obtain ⟨r,dispatch,finish⟩ := Contracts.Attempt.reply_exec pending (parts.machine.seccomp _ _ (Contracts.Attempt.ref_task c).1) step
  obtain ⟨⟨_, ready, noRestore⟩, ordinary⟩ := KernelFrame.handlerKept parts.machine pending dispatch
  have how := CallPolicy.completionBlocked finish ready ⟨noRestore, ordinary rfl⟩ found phase
  rw [nr] at dispatch
  let raw := Engine.syscallArguments c.entry.context
  have oneNat : raw.arg3.toNat = 1 := by rw [show raw.arg3 = 1 from one]; rfl
  have lookup : catalog.lookup 1 = some (fun a => growingStacks (Syscalls.Files.Write.execute (.decode a))) := rfl
  obtain ⟨last,body,eq⟩ := blocked_catalog_handler lookup dispatch how
  obtain ⟨start,grew,inner,bodyRan,final⟩ :=
    KernelFrame.stack_retries (Q := fun out k => ∃ start : Context, KernelFrame.Grows s.external start.kernel ∧
      ∃ inner : Context, (Syscalls.Files.Write.execute (.decode raw)).run start = .ok (out,inner) ∧ k = inner.kernel)
      (fun grow act => ⟨_,grow,_,act,rfl⟩) body
  obtain ⟨tid,t,en,sel,hit,blocked⟩ := SendWait.first_write_wait c grew parts.machine.sockets slot live target oneNat bodyRan
  have kernel := eq.trans final
  cases Option.some.inj (sel.symm.trans (kernel ▸ blocked_current how finish))
  have obs := ((privconst% ProvableZdr.Gate.Contracts.Wire.ReadReply ProvableZdr.Gate.Contracts.Wire.block_observed)
    how (kernel ▸ hit) blocked finish).1
  have same : Task.Phase.blocked c.entry wait = .blocked en (.socket (.vsock (.send (SendWait.scalar raw file opened)))) := by
    simpa only [found,Option.map_some,phase,Option.some.injEq] using obs
  exact ⟨_,by simpa only [nr,show (1 : BitVec 64) ≠ 0 by decide,ite_false] using (Task.Phase.blocked.inj same).2⟩

end ProvableZdr.Gate.Proof.Boot.K2d
