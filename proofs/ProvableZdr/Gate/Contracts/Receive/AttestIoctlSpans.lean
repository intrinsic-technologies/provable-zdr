import ProvableZdr.Gate.Contracts.Wire.AttestIoctlOperands
import ProvableZdr.Gate.Contracts.Receive.AttestIoctlIssue
import ProvableZdr.Gate.Contracts.Receive.AttestVisibleSpan
import ProvableZdr.Gate.Contracts.Wire.AttestRawSetup

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser CallSetup X86 X86Proofs X86.UserProcess
open ProvableZdr.Gate.Contracts.Wire

/-- Recover the raw-header stores and the following ioctl argument setup
from a single marked SYSCALL. Both spans end on this invocation. -/
theorem attest_ioctl_preparation {h issue w} (inv : Invariant installed h issue.before w)
    (record : parentInstruction issue = some ioctlPrelude.issue) (coverage : GateTransferCoverage)
    (push : WrapperEntryPush ioctlPrelude.entry) :
    ∃ raw s start t pre load tail, raw = pre ++ load :: tail ∧ parentInstruction load = some 0x402eb8 ∧
      AttestGateSpan 0x402ec8 [0x402eec] raw s start t ∧ t.RIP = 0x402eec ∧
      AttestGateSpan 0x402eec [0x4000f6] start t h issue.before ∧
      s.regValue .rcx = 0x447bb0 ∧ s.regValue .rax = memLoad load.before.external 0x447a60 64 ∧
      s.regValue .rbx = load.before.regValue .rbx := by
  obtain ⟨pre,cs,ci,cu,body,old,setup,split,live,caller,_,_,wrappers,begin,stores,shown,visible⟩ :=
    attest_ioctl_issue_prefix inv record coverage push
  let call : Edge := ⟨cs,.run ci,cu,[]⟩
  have callPC : parentInstruction call = some 0x402efc := by simp [parentInstruction,call,live.1,live.2,caller]
  have all : h = old ++ (setup ++ call :: body) := by rw [split,begin]; simp only [List.append_assoc,call]
  have rows : (setup ++ call :: body).filterMap parentInstruction =
      [0x402eb8,0x402ec0,0x402ec8,0x402ed0,0x402ed8,0x402ee0] ++
      0x402eec :: [0x402ef4,0x402efc,0x4000e0,0x4000e3,0x4000e8,0x4000eb,0x4000ee,0x4000f1] := by
    rw [List.filterMap_append,List.filterMap_cons,callPC,wrappers,stores]; rfl
  have visit : ∀ e ∈ setup ++ call :: body, ∃ pc, parentAt e.before pc := by
    intro e mem
    rcases List.mem_append.mp mem with before | after
    · exact shown e before
    rcases List.mem_cons.mp after with rfl | later
    · exact ⟨_,_,Control.activeContext live.1 live.2,rfl⟩
    · exact visible e later
  let A : List (BitVec 64) := [0x402eb8,0x402ec0,0x402ec8,0x402ed0,0x402ed8,0x402ee0]
  let B : List (BitVec 64) := [0x402ef4,0x402efc,0x4000e0,0x4000e3,0x4000e8,0x4000eb,0x4000ee,0x4000f1]
  change (setup ++ call :: body).filterMap parentInstruction = A ++ 0x402eec :: B at rows
  obtain ⟨left,right,cut,leftRows,tailRows⟩ := List.filterMap_eq_append_iff.mp rows
  obtain ⟨idle,x,tail,cutTail,quiet,mark,postRows⟩ := List.filterMap_eq_cons_iff.mp tailRows
  let parts := left ++ idle
  let start := old ++ parts
  have whole : h = start ++ x :: tail := by rw [all,cut,cutTail]; simp only [start,parts,List.append_assoc]
  have seenParts : ∀ e ∈ parts, ∃ ip, parentAt e.before ip := by
    intro e mem
    apply visit
    rw [cut,cutTail,←List.append_assoc]
    exact List.mem_append_left _ mem
  have seenTail : ∀ e ∈ x :: tail, ∃ ip, parentAt e.before ip := by
    intro e mem
    apply visit
    rw [cut,cutTail]
    exact List.mem_append_right _ (List.mem_append_right _ mem)
  have remaining : (x :: tail).filterMap parentInstruction = 0x402eec :: B := by
    rw [List.filterMap_cons_some mark,postRows]
  have args : AttestGateSpan 0x402eec [0x4000f6] start x.before h issue.before := by
    rw [whole] at inv ⊢
    apply attest_span_of_visible inv mark (by decide) seenTail
    intro ip member
    rw [remaining] at member
    intro bad
    rw [List.mem_singleton.mp bad] at member
    exact (by decide : (0x4000f6 : BitVec 64) ∉ 0x402eec :: B) member
  obtain ⟨v,archive⟩ := inv.prefix start.length x (by rw [whole]; simp)
  have atArgs : Invariant installed start x.before v := by rw [whole] at archive; simpa only [List.take_left] using archive
  have partsRows : parts.filterMap parentInstruction = [0x402eb8,0x402ec0] ++ 0x402ec8 :: [0x402ed0,0x402ed8,0x402ee0] := by
    simp only [parts,List.filterMap_append,leftRows,List.filterMap_eq_nil_iff.mpr quiet,List.append_nil]; rfl
  obtain ⟨raw,y,_,_,_,atRaw,storePC,header⟩ :=
    attest_span_from_rows (pre := old) (rows := parts) (A := [0x402eb8,0x402ec0]) (pc := 0x402ec8)
      (B := [0x402ed0,0x402ed8,0x402ee0]) (exits := [0x402eec]) atArgs rfl partsRows seenParts (by decide)
      (by intro ip mem same; have eq := List.mem_singleton.mp same; subst ip; exact (by decide : (0x402eec : BitVec 64) ∉ [0x402ec8,0x402ed0,0x402ed8,0x402ee0]) mem)
  obtain ⟨_,_,_,pc⟩ := parentInstruction_source mark
  obtain ⟨_,_,on,ip⟩ := parentInstruction_source storePC
  obtain ⟨prior,load,tail,splitLoad,ran,rcx,rax,rbx⟩ := ioctl_header_at_first_store atRaw on ip coverage
  exact ⟨raw,y.before,start,x.before,prior,load,tail,splitLoad,ran,header,pc,args,rcx,rax,rbx⟩

end ProvableZdr.Gate.Proof.Receive
