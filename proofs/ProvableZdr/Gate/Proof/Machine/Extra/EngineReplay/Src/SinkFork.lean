import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkCloses
import ProvableZdr.Gate.Proof.Machine.Extra.ForkSeed
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFork
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open Sub.Pid1FdSources Sub.Pid1FdSources.PipeSlots Sub.Pid1OpenSites CallSetup Census Census.Prov Sub.Kept
open Extra.ChildTrack
set_option quotPrecheck false
local notation "statusTest" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords ProvableZdr.Gate.Proof.Sub.Pid1FdSources.statusTest
local notation "afterTest" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords ProvableZdr.Gate.Proof.Sub.Pid1FdSources.afterTest
local notation "statusClosed" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords ProvableZdr.Gate.Proof.Sub.Pid1FdSources.statusClosed
local notation "afterClosed" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords ProvableZdr.Gate.Proof.Sub.Pid1FdSources.afterClosed

private def Pair (h : List Edge) (_s : KernelState) : Prop :=
  ∃ (pipe : PipeId) (r w : OpenFile), pid1FdLedger h 4 = some r ∧ r.target = .pipe pipe ∧
    r.status = 0 ∧ pid1FdLedger h 5 = some w ∧ w.target = .pipe pipe

private theorem transfer {h g t s} (old : Pair g t) (ledger : pid1FdLedger h = pid1FdLedger g) : Pair h s := by
  simpa only [Pair,ledger] using old

private theorem atReturn (agree : SourceAgreement) (bss : BssFdStepSrc) {h s}
    (status : PipeReturn .third h s) (ok : s.regValue .rax = 0) : Pair h s := by
  obtain ⟨_,_,⟨out⟩,okO,sameO,bytesO⟩ := previousPipeReturn bss true
    status.prior status.source (here_pending status.call) status.issue status.caller
  obtain ⟨_,_,⟨input⟩,okI,sameI,bytesI⟩ := previousPipeReturn bss false
    out.prior out.source (here_pending out.call) out.issue out.caller
  obtain ⟨ri,wi,i⟩ := input.chosen okI
  obtain ⟨ro,wo,o⟩ := out.chosen okO
  obtain ⟨rs,ws,k⟩ := status.chosen ok
  have io := input.ordered_of_agreement agree out i o sameI
  have os := out.ordered_of_agreement agree status o k sameO
  obtain ⟨_,_,_,_,ti⟩ := i.tables
  obtain ⟨_,_,_,_,to_⟩ := o.tables
  obtain ⟨_,_,_,_,ts⟩ := k.tables
  have sorted := And.intro ti.choice.ordered (And.intro to_.choice.ordered ts.choice.ordered)
  have lo := i.range.1
  have hi := k.range.2
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ : ri = 2 ∧ wi = 3 ∧ ro = 4 ∧ wo = 5 ∧ rs = 6 ∧ ws = 7 := by omega
  have inR := (out.ledgerFile 4).trans (o.files 4)
  have inW := (out.ledgerFile 5).trans (o.files 5)
  simp only [ite_true,ite_false,show ¬ (4 : Nat) = 5 by decide] at inR inW
  obtain ⟨r,hr,pr,sr⟩ := status.keepEnd_of_agreement agree (sameO ▸ inR) (show (Llama2c.pipeFile _ 0).target = _ from rfl)
  obtain ⟨w,hw,pw,_⟩ := status.keepEnd_of_agreement agree (sameO ▸ inW) (show (Llama2c.pipeFile _ 1).target = _ from rfl)
  exact ⟨_,r,w,hr,pr,sr,hw,pw⟩

private theorem atFall (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x402c4d) : Pair h s := by
  have live : ∃ p ∈ (statusTest).live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,List.mem_singleton_self _,⟨by change 0x402c44 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x402c4d; rw [pc]; decide,List.nil_prefix⟩⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,stack⟩,regs,ledger,kept⟩ :=
    wordRow_anchor bss statusClosed (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x400117 [0x402c3f] := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x400117 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  obtain ⟨ret⟩ := pipeReturn_at (which := .third) bss prev past selected ip stack
  have rax : s.regValue .rax = e.before.regValue .rax := (regs .rax (by decide)).trans
    (reg_kept (pc := 0x400117) (reg := .rax) (by decide +kernel) prev selected (congrArg BitVec.toNat ip) step)
  have sign := pipeFall_nonnegative .third inv src on (congrArg BitVec.toNat pc)
  have ok := ret.result.resolve_left (by rw [← rax,sign]; decide)
  exact transfer (atReturn agree bss ret ok) ledger

private theorem atLoad (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4033ef) :
    Pair h s := by
  have live : ∃ p ∈ (afterTest).live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4032c7,0x4033ef,[]⟩, by decide, ⟨by change 0x4032c7 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x4033ef; rw [pc]; decide, List.nil_prefix⟩⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,_⟩,_,ledger,kept⟩ :=
    wordRow_anchor bss afterClosed (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x402c4d := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x402c4d := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  exact transfer (atFall agree bss prev past selected ip) ledger

private theorem pendingPair {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 57) :
    Pair h s := by
  have agree : SourceAgreement := fun inv src => Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine
  have bss : BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have load : AtInputLoad Pair := fun inv src on pc =>
    ⟨atLoad agree bss inv src on pc,(ends_at_input_close_load_of_agreement agree bss inv src on pc).1.2⟩
  have keep : SurvivesInputClose Pair := by
    intro g h t s old _ table
    obtain ⟨p,r,w,hr,rt,rs,hw,wt⟩ := old
    obtain ⟨r',hr',rs',pr⟩ := (table 4 (by decide)).2 r hr
    obtain ⟨w',hw',_,pw⟩ := (table 5 (by decide)).2 w hw
    exact ⟨p,r',w',hr',(pr.eq ⟨by rw [rt]; nofun,by rw [rt]; nofun,by rw [rt]; nofun⟩).trans rt,
      rs'.trans rs,hw',(pw.eq ⟨by rw [wt]; nofun,by rw [wt]; nofun,by rw [wt]; nofun⟩).trans wt⟩
  obtain ⟨_,row,ph⟩ := pendingSyscall_lookup call
  have rip : call.entry.returnPoint.rip = 0x400216 := BitVec.eq_of_toNat_eq (src.extra.pendingFork _ _ row ph number).2.1
  have pc : (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x400214 := by
    change (call.entry.returnPoint.rip - 2).toNat = _; rw [show call.entry.returnPoint.rip = 0x400216 from rip]; rfl
  exact claim_in_fork_wrapper (claim := Pair) bss (fun old ledger _ => transfer old ledger)
    (fun inv src => after_input_close_of_agreement agree bss keep load inv src)
    inv src (here_pending call) (by omega) (by omega)

theorem birthReader {h f t p w} (inv : Invariant installed h f.before w) (src : SourceFacts h f.before)
    (birth : Birth h f t p) (step : Engine.step P f.before f.decision = .next f.after f.events) :
    ∃ r, pid1FdLedger h 4 = some r ∧ r.target = .pipe p.output ∧ r.status = 0 := by
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,saved,nr,_⟩ := birth.2.2.2.1
  have childFile : descriptorFile? f.after t 5 = some (Llama2c.pipeFile p.output 1) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,five,_⟩ := birth
    exact five
  rcases fork_observation_origin seen rfl rfl with ⟨a,d,_⟩ | ⟨_,task,en,wait,_,row,ph,_⟩
  · obtain ⟨s,d',u,es⟩ := f
    change d' = .reply a at d; subst d'
    have copy := forkCopies_of_reply inv src.machine saved nr step seen
    have disk := (copy.descriptors 5).1.symm.trans childFile
    obtain ⟨id,r,w,rd,rt,rs,wr,wt⟩ := pendingPair inv src call nr
    obtain ⟨v,at5,_,kind⟩ := (Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine).held 5 w wr
    cases Option.some.inj (disk.symm.trans at5)
    have eq := (kind.eq ⟨by rw [wt]; nofun,by rw [wt]; nofun,by rw [wt]; nofun⟩).trans wt
    exact ⟨r,rd,rt.trans eq.symm,rs⟩
  · obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at ph; contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFork
