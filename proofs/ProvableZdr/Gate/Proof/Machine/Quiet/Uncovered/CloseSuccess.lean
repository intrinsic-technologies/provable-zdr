import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentCloses
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources Sub.Pid1OpenSites

/-- The saved BSS word selects a descriptor which is still held by PID 1. -/
private def LiveWord (c : ParentClose) (h : List Edge) (s : KernelState) : Prop :=
  (∃ f, pid1FdLedger h c.fd = some f) ∧ Sub.Pid1FdSources.WordAt s c.addr c.fd

private theorem laterWord {d c : ParentClose} (other : d.fd ≠ c.fd)
    (apart : d.addr + 4 ≤ c.addr ∨ c.addr + 4 ≤ d.addr) : c.Survives (LiveWord d) := by
  intro g h t s old words table
  obtain ⟨⟨f,held⟩,word⟩ := old
  obtain ⟨f',hit,_⟩ := (table d.fd other).2 f held
  exact ⟨⟨f',hit⟩,words (by cases d <;> decide) apart word⟩

private def fromFork : Row where
  anchors := [Span.at 0x40020f]
  live := [⟨0x400214,0x400216,[]⟩,⟨0x4037aa,0x4037c3,[]⟩]


set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The fork wrapper and the path to the input reader's load preserve all three
ledger entries and all three words, including on intervening child steps. -/
private theorem atFirstLoad (agree : SourceAgreement) (bss : BssFdStepSrc)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x4037c3) : LiveWord .input h s ∧ LiveWord .output h s ∧ LiveWord .status h s := by
  have live : ∃ p ∈ fromFork.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4037aa,0x4037c3,[]⟩,by decide,by change 0x4037aa ≤ s.RIP.toNat; omega,Nat.le_of_eq pc,List.nil_prefix⟩
  obtain ⟨_,e,_,_,prev,past,_,sel,step,⟨p,mem,lo,hi,_⟩,_,ledger,words⟩ :=
    wordRow_anchor bss (r := fromFork) (by kept_closed fromFork) (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x40020f := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x40020f := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  have inWrapper : 0x400200 ≤ e.before.RIP.toNat ∧ e.before.RIP.toNat ≤ 0x400214 := by rw [ip]; decide
  have load : InputCloseMaterial := fun inv src on pc =>
    (ends_at_input_close_load_of_agreement agree bss inv src on pc).1
  have material := forkMaterial_in_wrapper bss (forkMaterialAtClose_of_agreement agree bss load)
    prev past (here_capture sel) inWrapper.1 inWrapper.2
  have parentLoad : AtInputLoad ParentEnds := by
    intro g t v before earlier selected pc
    obtain ⟨⟨_,fd⟩,«ends»⟩ := ends_at_input_close_load_of_agreement agree bss before earlier selected pc
    exact ⟨«ends»,fd⟩
  have keep : SurvivesInputClose ParentEnds := by
    intro g h t s «ends» words table
    exact (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.parentEnds_survive) «ends» words table
  have parents := claim_in_fork_wrapper bss (claim := ParentEnds) (fun old => old.transport)
    (fun inv src => after_input_close_of_agreement agree bss keep parentLoad inv src)
    prev past (here_capture sel) inWrapper.1 inWrapper.2
  have bytes a tag := (words a tag).trans (bss prev past step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by cases eq) a tag)
  have mat := material.transport ledger bytes
  have status := (parents.transport ledger bytes).writer
  obtain ⟨rd,wr,_,_,read,_,_,write,_⟩ := mat.ends
  obtain ⟨file,_,writer,_⟩ := status.slot
  exact ⟨⟨⟨rd,read⟩,mat.input⟩,⟨⟨wr,write⟩,mat.output⟩,⟨⟨file,writer⟩,status.word⟩⟩

private theorem atLoad (agree : SourceAgreement) (bss : BssFdStepSrc) (c : ParentClose) :
    c.AtLoad (fun h _ => ∃ f, pid1FdLedger h c.fd = some f) := by
  have afterInput : ParentClose.input.Survives (fun h s => LiveWord .output h s ∧ LiveWord .status h s) := by
    intro g h t s old words table
    exact ⟨laterWord (d := .output) (c := .input) (by decide) (by decide) old.1 words table,
      laterWord (d := .status) (c := .input) (by decide) (by decide) old.2 words table⟩
  have second {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
      (pc : s.RIP.toNat = ParentClose.output.load) : LiveWord .output h s ∧ LiveWord .status h s := by
    apply ParentClose.at_next_of_agreement agree bss afterInput _ inv src on pc
    intro g t v before earlier sel loc
    obtain ⟨rd,wr,st⟩ := atFirstLoad agree bss before earlier sel loc
    exact ⟨⟨wr,st⟩,rd.2⟩
  intro h s w inv src on pc
  cases c with
  | input => exact (atFirstLoad agree bss inv src on pc).1
  | output => exact (second inv src on pc).1
  | status =>
    apply ParentClose.at_next_of_agreement agree bss
      (laterWord (d := .status) (c := .output) (by decide) (by decide)) _ inv src on pc
    intro g t v before earlier sel loc
    obtain ⟨wr,st⟩ := second before earlier sel loc
    exact ⟨st,wr.2⟩

private theorem returnedZero (c : ParentClose) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400234)
    (chain : [c.caller] <+: callSites h) : s.regValue .rax = 0 := by
  have agree : SourceAgreement := fun prior facts => Sub.Pid1Table.ledgerAgrees_of_history prior facts.prefixMachine
  have bss : BssFdStepSrc := Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  obtain ⟨g,e,post,t,entry,v,cut,quiet,was,carries,cap,set,idle⟩ := setter_return inv src on (by rw [pc]; decide +kernel)
  obtain ⟨_,before⟩ := inv_at inv cut
  have earlier := src_at src cut
  have step := step_at inv cut
  obtain ⟨row, back⟩ := complete_row earlier.machine was carries v
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400232 := by
    have add : (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat := by rw [← back, ← cap]; rfl
    rw [pc] at add
    change _ + 2 = 0x400234 at add
    omega
  rw [ip] at row
  have num := row_number row (m := 3) (by decide +kernel)
  have nr : Engine.syscallNumber entry.context = 3 := BitVec.toNat_inj.mp num
  have calls := fdCallsAt before earlier
  have member : (Engine.syscallNumber entry.context).toNat ∈ [2,3,41,293] := by rw [num]; decide
  have phase : t.phase = .syscall entry := by
    rcases carries with ph | ⟨wait,ph⟩ | ⟨code,ph⟩
    · exact ph
    · exact (calls.notBlocked t entry wait was ph member).elim
    · exact (earlier.machine.pid1Ctx.not_interrupted was ph).elim
  have same (c : KernelData.PendingSyscall e.before.external pid1) : c.entry = entry := by
    obtain ⟨_,found,ph⟩ := pendingSyscall_lookup c
    cases Option.some.inj (found.symm.trans was)
    exact Task.Phase.syscall.inj (ph.symm.trans phase)
  have stack : callSites h = callSites g := cut ▸ callSites_quiet
    (fun y mem => by rcases List.mem_cons.mp mem with rfl | rest; exact quiet; exact (idle y rest).2)
  have here : Here e.before (Pid1Prov.savedIssueContext entry) := .inr ⟨t,entry,was,.inl phase,rfl⟩
  obtain ⟨file,held⟩ := ParentClose.held_at_issue bss (atLoad agree bss c) before earlier here ip (stack ▸ chain)
  obtain ⟨tag,fd⟩ := fdReply_of_complete earlier.machine calls step was carries member set
  obtain ⟨call,_,_,value,_,_,returns,_,effect⟩ := fdReply_effect before earlier.machine step fd (agree before earlier)
  have eq := returns _ set
  rw [same call] at effect eq
  have closed := effect.closed num
  change pid1FdLedger g ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = some file at held
  rcases closed with ⟨_,free,_⟩ | ⟨zero,_⟩
  · rw [free] at held; cases held
  · exact ((congrArg (fun ctx : ThreadContext => ctx.get .rax) eq).trans (complete_rax entry value)).trans zero

/-- PID 1's three post-fork request-cleanup closes return a nonnegative result. -/
theorem parentCloseSuccess {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400234)
    (caller : [0x4037d9] <+: callSites h ∨ [0x4037fd] <+: callSites h ∨ [0x403821] <+: callSites h) :
    0 ≤ (s.regValue .rax).toInt := by
  have zero : s.regValue .rax = 0 := by
    rcases caller with a | b | c
    · exact returnedZero .input inv src on pc a
    · exact returnedZero .output inv src on pc b
    · exact returnedZero .status inv src on pc c
  rw [zero]; decide

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
