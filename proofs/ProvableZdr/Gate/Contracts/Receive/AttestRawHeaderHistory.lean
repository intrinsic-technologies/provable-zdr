import ProvableZdr.Gate.Contracts.Receive.AttestIoctlSpans
import ProvableZdr.Gate.Contracts.Receive.AttestIoctlMemory
import ProvableZdr.Gate.Contracts.Wire.AttestMeasuredReply

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser CallSetup X86 X86Proofs X86.UserProcess
open ProvableZdr.Gate.Contracts.Wire

private theorem span_input {pc exits h s last t} (span : AttestGateSpan pc exits h s last t) :
    ∃ w, Invariant installed h s w ∧ Control.selected s ∧ s.RIP = pc ∧ ∃ tail, last = h ++ tail := by
  cases span with
  | @reached tail first _ w inv active site _ =>
    obtain ⟨v,start⟩ := inv.prefix h.length first (by simp)
    exact ⟨v,by simpa using start,active,site,first :: tail,rfl⟩

/-- Locate the length load of this ioctl invocation. Its encoder cursor and
session pointer suffice to recover the pending history after any reply-free delay. -/
theorem attest_ioctl_length_cut {h issue delay r w}
    (inv : Invariant installed (h ++ issue :: delay) r w)
    (record : parentInstruction issue = some ioctlPrelude.issue)
    (coverage : GateTransferCoverage) (push : WrapperEntryPush ioctlPrelude.entry)
    (wait : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) :
    ∃ pre load tail, h = pre ++ load :: tail ∧ parentInstruction load = some 0x402eb8 ∧
      (memLoad load.before.external 0x447a60 64 = 143 → load.before.regValue .rbx = 0x44e040 →
        AttestIoctlHistory (h ++ issue :: delay) r) := by
  obtain ⟨w',snap⟩ := inv.prefix h.length issue (by simp)
  have src : Invariant installed h issue.before w' := by simpa using snap
  obtain ⟨raw,words,start,setup,_,_,_,_,_,stores,setupPC,args,_,_,_⟩ :=
    attest_ioctl_preparation src record coverage push
  obtain ⟨v,atRaw,on,storePC,rest,firstSplit⟩ := span_input stores
  obtain ⟨_,_,_,_,after,nextSplit⟩ := span_input args
  obtain ⟨pre,load,mid,lea,tail,i,j,rawSplit,loadAt,live,ip,run,gap,live',ip',run',gap'⟩ :=
    ioctl_header_source atRaw on storePC coverage
  have loadSplit : h = pre ++ load :: (mid ++ lea :: (tail ++ rest ++ after)) := by
    simp [nextSplit,firstSplit,rawSplit,List.append_assoc]
  refine ⟨pre,load,_,loadSplit,loadAt,?_⟩
  intro length session
  obtain ⟨caller,cs,ci,cu,body,_,_,callerSplit,active,callerPC,call,first,_,_,_,_,_⟩ :=
    attest_ioctl_issue_prefix src record coverage push
  obtain ⟨k,choice,selected,issuePC⟩ := parentInstruction_source record
  have kept := (ioctl_wrapper_frame (base := 0x447a50) (count := 32) args issuePC (by decide)).2
  cases issue with
  | mk t d u es =>
    change d = .run k at choice
    subst d
    have through := attest_ioctl_unwritten_to_reply inv selected issuePC wait 0x447a50 32
    rw [rawSplit] at atRaw stores
    rw [callerSplit] at kept args through inv ⊢
    exact .reached atRaw live ip run length session gap live' ip' run' gap' stores setupPC
      (kept.append through) args inv active callerPC call first issuePC wait

/-- At any pending ioctl, the two operands of the measured length load
determine the raw header for this very invocation. -/
theorem attest_pending_ioctl_header (coverage : GateTransferCoverage) (machine : ReachedMachineInv)
    (issued : SavedEntryIssue) {h s w} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some p)
    (number : Engine.syscallNumber p.entry.context = 16) :
    ∃ pre load tail, h = pre ++ load :: tail ∧ parentInstruction load = some 0x402eb8 ∧
      (memLoad load.before.external 0x447a60 64 = 143 → load.before.regValue .rbx = 0x44e040 →
        AttestIoctlHistory h s) := by
  obtain ⟨before,issue,delay,rfl,mark,wait,_⟩ := attest_ioctl_saved_operands coverage machine issued inv p pending number
  obtain ⟨pre,load,body,split,atLoad,header⟩ := attest_ioctl_length_cut inv mark coverage
    (measured_wrapper_entry_push coverage machine (by decide)) wait
  exact ⟨pre,load,body ++ issue :: delay,by simp [split,List.append_assoc],atLoad,header⟩

end ProvableZdr.Gate.Proof.Receive
