import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkCloses
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites Sub.Pid1FdSources
open Sub.Pid1FdSources.ParentClose
set_option quotPrecheck false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
local notation "tailRow" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentCloses ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentClose.tailRow
local notation "tailClosed" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentCloses ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentClose.tailClosed
local notation "after_reset" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentCloses ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentClose.after_reset
local notation "at_issue" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentCloses ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentClose.at_issue
local notation "fromFork" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads ProvableZdr.Gate.Proof.Sub.Pid1FdSources.fromFork
local notation "fromClosed" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads ProvableZdr.Gate.Proof.Sub.Pid1FdSources.fromClosed
local notation "Readers" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Readers
local notation "BothWriters" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads ProvableZdr.Gate.Proof.Sub.Pid1FdSources.BothWriters
local notation "NextWriter" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads ProvableZdr.Gate.Proof.Sub.Pid1FdSources.NextWriter
local notation "readers_survive" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads ProvableZdr.Gate.Proof.Sub.Pid1FdSources.readers_survive
private theorem atNext (agree : SourceAgreement) (bss : BssFdStepSrc) {c claim}
    (survives : Survives c claim) (start : AtLoad c claim) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = c.next) :
    claim h s := by
  have live : ∃ p ∈ (tailRow c).live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨c.caller+5,c.next,[]⟩,by cases c <;> decide,by change c.caller+5 ≤ s.RIP.toNat; rw [pc]; cases c <;> decide,
      Nat.le_of_eq pc,List.nil_prefix⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,stack⟩,_,ledger,words⟩ :=
    wordRow_anchor bss (tailClosed c) (by cases c <;> decide +kernel) (by cases c <;> decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  rcases List.mem_cons.mp mem with rfl | last
  · exact (after_reset (ctx := ThreadContext.capture e.after) survives bss start prev past selected
      (Nat.le_antisymm hi lo) step ledger words rfl).1
  · obtain rfl : p = Span.at 0x400234 [c.caller] := List.mem_singleton.mp last
    have ip : e.before.RIP = 0x400234 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have old := after_close_return_of_agreement agree bss (at_issue bss survives start) (fun old table bytes =>
      survives old (fun range _ => wordAt_of_eq (fd_pipes range.1 range.2) bytes) table)
      prev past selected ip stack
    apply survives.copy old ledger
    intro a tag
    exact (words a tag).trans (bss prev past step (fun _ _ _ => ip ▸ (by decide))
      (fun _ _ eq => by cases eq) a tag)

private theorem parentEndsAtFork (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (lo : 0x400200 ≤ ctx.RIP.toNat) (hi : ctx.RIP.toNat ≤ 0x400214) : ParentEnds h s := by
  have atLoad : AtInputLoad ParentEnds := by
    intro g t v before past on pc
    obtain ⟨⟨_,fd⟩,«ends»⟩ := ends_at_input_close_load_of_agreement agree bss before past on pc
    exact ⟨«ends»,fd⟩
  apply claim_in_fork_wrapper bss (fun old => old.transport) _ inv src here lo hi
  intro g t v before past
  apply after_input_close_of_agreement (claim := ParentEnds) agree bss _ atLoad before past
  intro g h t s old words table
  exact
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords ProvableZdr.Gate.Proof.Sub.Pid1FdSources.parentEnds_survive) old words table

private theorem after_fork (agree : SourceAgreement) (bss : BssFdStepSrc) : ParentClose.AtLoad .input BothWriters := by
  intro h s w inv src on pc
  change s.RIP.toNat = 0x4037c3 at pc
  have live : ∃ p ∈ (fromFork).live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4037aa,0x4037c3,[]⟩,by decide,⟨by change 0x4037aa ≤ s.RIP.toNat; omega,Nat.le_of_eq pc,List.nil_prefix⟩⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,_⟩,_,ledger,words⟩ :=
    wordRow_anchor bss fromClosed (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x40020f := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x40020f := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  have child := forkMaterial_in_wrapper bss (forkMaterialAtClose_of_agreement agree bss (fun inv src on pc => (ends_at_input_close_load_of_agreement agree bss inv src on pc).1))
    prev past (here_capture selected) (by change 0x400200 ≤ e.before.RIP.toNat; rw [ip]; decide)
    (by change e.before.RIP.toNat ≤ 0x400214; rw [ip]; decide)
  have parent := parentEndsAtFork agree bss prev past (here_capture selected)
    (by change 0x400200 ≤ e.before.RIP.toNat; rw [ip]; decide)
    (by change e.before.RIP.toNat ≤ 0x400214; rw [ip]; decide)
  have bytes a tag := (words a tag).trans (bss prev past step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by cases eq) a tag)
  have c := child.transport ledger bytes
  have r := parent.transport ledger bytes
  exact ⟨⟨⟨⟨r.output,r.marker⟩,r.writer.word⟩,c.output⟩,c.input⟩

theorem atCloseIssue (c : ParentClose) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x400232) (head : [c.caller] <+: callSites h) :
    ((ctx.get .rdi).setWidth 32).toNat = c.fd := by
  have agree : SourceAgreement := fun inv src => Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine
  have bss : BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have one : ParentClose.input.Survives BothWriters := by
    intro g h t s old words table
    exact ⟨⟨readers_survive .input old.1.1 words table,words (by decide) (by decide) old.1.2⟩,
      words (by decide) (by decide) old.2⟩
  have two : ParentClose.output.Survives NextWriter := by
    intro g h t s old words table
    exact ⟨readers_survive .output old.1 words table,words (by decide) (by decide) old.2⟩
  have atTwo : ParentClose.AtLoad .output NextWriter :=
    fun before past sel ip => atNext agree bss one (after_fork agree bss) before past sel ip
  have atThree : ParentClose.AtLoad .status Readers :=
    fun before past sel ip => atNext agree bss two atTwo before past sel ip
  cases c with
  | input => exact (at_issue bss one (after_fork agree bss) inv src here pc head).2
  | output => exact (at_issue bss two atTwo inv src here pc head).2
  | status => exact (at_issue bss (readers_survive .status) atThree inv src here pc head).2

/-- A close while the child still has a task can touch only slots 2, 5, or 7. -/
theorem liveCloseFd {h s w tid t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (out : outstandingChild h = some tid) (found : s.external.task? tid = some t)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 3) :
    ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat ∈ [2,5,7] := by
  obtain ⟨row,phase,_⟩ := Contracts.Attempt.ref_task call
  obtain ⟨pc,ret,regs,_⟩ := src.machine.pid1Ctx.pending row phase
  have one : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232 := by decide
  have ip : (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x400232 := by
    change (call.entry.returnPoint.rip - 2).toNat = _
    rw [ret]; change (pc + 2 - 2).toNat = _; rw [BitVec.add_sub_cancel]
    exact one _ regs.row (by change (Engine.syscallNumber call.entry.context).toNat = 3; rw [number]; rfl)
  have here := here_pending call
  obtain ⟨p,listed,lo,hi,stack⟩ := Sub.ChildReadEnds.ForkSlot.region inv src out found _ here
  rw [ip] at lo hi
  have heads : ∀ p ∈ Sub.ChildReadEnds.forkWaitSpans, p.lo ≤ 0x400232 → 0x400232 ≤ p.hi →
      p.chain = [ParentClose.input.caller] ∨ p.chain = [ParentClose.output.caller] ∨
      p.chain = [ParentClose.status.caller] := by decide
  have pick (c : ParentClose) (eq : p.chain = [c.caller]) :
      ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat ∈ [2,5,7] := by
    have val := atCloseIssue c inv src here ip (eq ▸ stack)
    change ((call.entry.context.get .rdi).setWidth 32).toNat ∈ _
    change ((call.entry.context.get .rdi).setWidth 32).toNat = _ at val
    rw [val]; cases c <;> decide
  rcases heads _ listed lo hi with a | b | c
  · exact pick .input a
  · exact pick .output b
  · exact pick .status c

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkCloses
