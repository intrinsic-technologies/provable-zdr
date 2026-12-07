import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Census.LiveCryptoDF
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs X86.UserProcess CallSetup Census.Prov Contracts.Reply

private theorem saved_keeps_stack {e : Edge} {entry} (held : SavedEntry e.before entry) : stackChange e = .keep := by
  apply Coverage.stackChange_of_peer
  cases ran : parentInstruction e with
  | none => rfl
  | some pc =>
    obtain ⟨_,_,on,_⟩ := parentInstruction_source ran
    obtain ⟨t,found,tag⟩ := held
    have user := on.2
    rw [found] at user
    rcases tag with tag | ⟨_,tag⟩ <;> simp [tag,Task.Phase.isUser] at user

/-- Recover the CALL which entered this pipe wrapper, even after the syscall
entry has spent several decisions pending. The same frame is still on top. -/
theorem savedPipeCaller_of_table {h s w entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (held : SavedEntry s entry) (ret : entry.returnPoint.rip = 0x400117) :
    ∃ pre e tail f, EntryInterval h entry pre e tail ∧ (callStack pre).head? = some f ∧
      (callStack h).head? = some f ∧ f.edge.before.RIP.toNat ∈ [0x402c16,0x402c2e,0x402c3f] ∧
      entry.context.get .r13 = f.edge.before.regValue .r13 := by
  obtain ⟨pre,e,tail,span⟩ := entry_interval inv.reached held
  obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [span.split])
  have prior : Invariant installed pre e.before v := by simpa [span.split] using archive
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past span.split
  obtain ⟨pc,seen,back⟩ := span.issuedSaved prior mi
  obtain ⟨i,choice,on,ip⟩ := parentInstruction_source seen
  have atSys : e.before.RIP = 0x400115 := by
    have eq := congrArg (fun a : BitVec 64 => a-2) (back.symm.trans ret)
    rw [BitVec.add_sub_cancel] at eq
    exact ip.trans eq
  have site : e.before.RIP ∈ syscallPCs := atSys ▸ (by decide : (0x400115 : BitVec 64) ∈ syscallPCs)
  let block := (0x400115,Wrappers.pre400115)
  obtain ⟨start,⟨f,head,_,caller,_,regs⟩,atIssue⟩ := callerAtIssue (b := block) (by decide +kernel)
    (by decide) prior extra.transfers (fun x mem => src.prefixMachine x (span.split ▸ List.mem_append_left _ mem))
    on (by rw [atSys]; rfl)
  have before : e.before.regValue .r13 = start.get .r13 := atIssue .r13
  have set : gateDirectSources (wrapperEntryPC block).toNat = [0x402c16,0x402c2e,0x402c3f] := by decide +kernel
  rw [set] at caller
  have stack : callStack h = callStack pre := by
    rw [span.split,show pre ++ e :: tail = (pre ++ [e]) ++ tail by simp]
    rw [(privconst% ProvableZdr.Gate.Census.LiveCryptoDF ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep)
      _ _ (fun x member => saved_keeps_stack (span.continuous x member).1)]
    rcases e with ⟨s,d,u,es⟩
    change d = .run i at choice
    subst d
    exact (issueMemory prior on site span.step).1
  refine ⟨pre,e,tail,f,span,head,stack ▸ head,caller,?_⟩
  obtain ⟨t,_,eq,_⟩ := measuredSyscall_pending prior on site (choice ▸ span.step)
  let saved := Syscall.entryOf (attemptState e.before i.bits)
  have found : e.after.external.task? pid1 = some {t with phase := .syscall saved} := by
    rw [eq]; simp [Syscall.pending,saved,Syscall.entryOf,task?_setTask]
  obtain ⟨u,look,tag⟩ := span.after
  cases Option.some.inj (look.symm.trans found)
  rcases tag with same | ⟨_,impossible⟩
  · rw [← Task.Phase.syscall.inj same]
    exact ((privconst% ProvableZdr.Gate.Census.Step ProvableZdr.Gate.Proof.Census.syscall_after_reg)
      (bits := i.bits) (r := .r13) (by decide) (by decide)).trans (before.trans (regs .r13 (by decide)))
  · contradiction

end ProvableZdr.Gate.Proof.Pid1Prov
