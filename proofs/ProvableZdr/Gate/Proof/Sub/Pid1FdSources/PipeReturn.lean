import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ReaderWords

/-! # Recovering the historical allocation at a selected pipe wrapper return -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls.Files
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites PipeSlots

/-- The state immediately after an archived edge is either the present source or the
source of the next archived edge. Both have the full source record. -/
private theorem source_after {h s w g e post} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (cut : h = g ++ e :: post) :
    ∃ v, Invariant installed (g ++ [e]) e.after v ∧ SourceFacts (g ++ [e]) e.after := by
  obtain ⟨_,last | next⟩ := anchor_edge (e0 := e) (cut ▸ inv.reached)
  · obtain ⟨rfl,rfl⟩ := last
    exact cut ▸ ⟨_,inv,src⟩
  · obtain ⟨y,tail,rfl,eq⟩ := next
    have split : h = (g ++ [e]) ++ y :: tail := by simpa using cut
    obtain ⟨v,prior⟩ := inv_at inv split
    exact eq ▸ ⟨v,prior,src_at src split⟩

/-- The response seen at the RET, including the caller that supplied the allocation
buffer, the archived states on both sides, and the facts kept since that response. -/
structure PipeReturn (which : Launch.Pipe2Which) (h : List Edge) (s : KernelState) where
  history : List Edge
  before : KernelState
  after_ : KernelState
  answers : List Syscalls.Answer
  events : List Event
  cursor : Cursor
  prior : Invariant installed history before cursor
  source : SourceFacts history before
  afterSlots : Pid1FdsSlots after_
  call : KernelData.PendingSyscall before.external pid1
  pending : before.external.pendingSyscall? pid1 = some call
  number : Engine.syscallNumber call.entry.context = 293
  buffer : (Engine.syscallArguments call.entry.context).arg1 = which.fildes
  flags : (Engine.syscallArguments call.entry.context).arg2 = 0x80000
  issue : (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x400115
  caller : [pipeCaller which] <+: callSites history
  ownership : which.priorMon history before
  step : Engine.step P before (.reply answers) = .next after_ events
  result : (s.regValue .rax).msb = true ∨ s.regValue .rax = 0
  rax : s.regValue .rax = after_.regValue .rax
  ledger : pid1FdLedger h = pid1FdLedger (history ++ [⟨before,.reply answers,after_,events⟩])
  postAgrees : Pid1FdsFrame → Agrees (pid1FdLedger h) after_
  words : ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte after_ a

private theorem reply_at {e : Edge} {c} (fd : fdReply e = some c) :
    ∃ answers, e.decision = .reply answers ∧ ∃ call, e.before.external.pendingSyscall? pid1 = some call := by
  cases d : e.decision with
  | reply a =>
    simp only [fdReply,d] at fd
    split at fd
    · obtain ⟨call,pending,_⟩ := Option.bind_eq_some_iff.mp fd
      exact ⟨a,rfl,call,pending⟩
    · cases fd
  | _ => simp [fdReply,d] at fd

private theorem caller_unique {which other : Launch.Pipe2Which} {L : List Nat}
    (first : [pipeCaller which] <+: L) (second : [pipeCaller other] <+: L) : which = other := by
  obtain ⟨xs,ofFirst⟩ := first
  obtain ⟨ys,ofSecond⟩ := second
  have eq := (List.cons.inj (ofFirst.trans ofSecond.symm)).1
  cases which <;> cases other <;> first | rfl | contradiction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pipeReturn_at (bss : BssFdStepSrc) {which h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400117)
    (chain : [pipeCaller which] <+: callSites h) : Nonempty (PipeReturn which h s) := by
  obtain ⟨g,e,post,t,entry,v,cut,quiet,was,carries,cap,set,idle⟩ := setter_return inv src on (by rw [pc]; decide +kernel)
  obtain ⟨_,before⟩ := inv_at inv cut
  have earlier := src_at src cut
  obtain ⟨_,afterInv,afterSrc⟩ := source_after inv src cut
  obtain ⟨row,back⟩ := complete_row earlier.machine was carries v
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400115 := by
    have add : (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat := by rw [← back, ← cap]; rfl
    rw [pc] at add
    change _ + 2 = 0x400117 at add
    omega
  rw [ip] at row
  have num := row_number row (m := 293) (by decide +kernel)
  have mem : (Engine.syscallNumber entry.context).toNat ∈ [2,3,41,293] := by rw [num]; decide
  have step := step_at inv cut
  obtain ⟨c,fd⟩ := fdReply_of_complete earlier.machine (fdCallsAt before earlier) step was carries mem set
  obtain ⟨a,d,call,pending⟩ := reply_at fd
  obtain ⟨_,hit,phase⟩ := pendingSyscall_lookup call
  cases Option.some.inj (hit.symm.trans was)
  have same : call.entry = entry := by
    rcases carries with ph | ⟨wait,ph⟩ | ⟨code,ph⟩ <;> rw [phase] at ph
    · exact Task.Phase.syscall.inj ph
    · cases ph
    · cases ph
  have nr : Engine.syscallNumber call.entry.context = 293 := same ▸ BitVec.toNat_inj.mp num
  obtain ⟨issue,other,stack,prep,prior⟩ := pending_allocation before earlier call nr
  have chains : callSites h = callSites g := cut ▸ callSites_quiet
    (fun y hit => by rcases List.mem_cons.mp hit with rfl | rest; exact quiet; exact (idle y rest).2)
  obtain rfl := caller_unique (chains ▸ chain) stack
  obtain ⟨c',pending',_,buf,flags,_⟩ := prep.call
  obtain rfl := Option.some.inj (pending'.symm.trans pending)
  have edge : e = ⟨e.before,.reply a,e.after,e.events⟩ := by cases e; simp_all
  have run := d ▸ step
  have done := Launch.pipe2_reply_step before earlier.machine (edge ▸ afterInv) afterSrc.machine
    which.fildes_cases prep run
  obtain ⟨solo,_,_,_,_,_,_,_,_,_,_,_,_,_,_,result⟩ := done
  have selected := Launch.selected_of_solo_prep solo
  have ctx := Option.some.inj (set.symm.trans (Control.activeContext selected.1 selected.2))
  have rax : s.regValue .rax = e.after.regValue .rax := congrArg (fun c : ThreadContext => c.get .rax) ctx
  have shown := Control.activeContext on.1 on.2
  exact ⟨⟨g,e.before,e.after,a,e.events,_,before,earlier,afterSrc.machine.fds.1,_,pending,nr,buf,flags,
    issue,stack,prior,run,rax ▸ result.imp And.left And.left,rax,edge ▸ idle_ledger inv src cut idle shown,
    fun frame => (idle_ledger inv src cut idle shown) ▸ agreesAt frame afterInv afterSrc,
    idle_words bss inv src cut idle shown⟩⟩

/-- Ordered descriptor choices and the full table effect at any successful return. -/
theorem PipeReturn.chosen {which h s} (ret : PipeReturn which h s) (ok : s.regValue .rax = 0) :
    ∃ rd wr, Pid1Prov.ForkPairReply ret.before ret.after_ which.fildes.toNat rd wr := by
  have flags : (Engine.syscallArguments ret.call.entry.context).arg2.setWidth 32 = OpenFlags.O_CLOEXEC := by
    rw [ret.flags]; rfl
  obtain ⟨rd,wr,reply⟩ := Pid1Prov.forkPair_at_reply ret.prior ret.source.machine ret.afterSlots
    ret.pending ret.number (ret.buffer ▸ which.fildes_cases) flags ret.step (ret.rax ▸ ok)
  exact ⟨rd,wr,ret.buffer ▸ reply⟩

/-- The successful allocation is the last ledger update before this return. -/
theorem PipeReturn.postAgrees_of_agreement {a g t} (first : PipeReturn a g t)
    (agree : SourceAgreement) : Agrees (pid1FdLedger g) first.after_ := by
  obtain ⟨_, recorded⟩ := fdReply_of_pipe2 (answers := first.answers) (u := first.after_)
    (es := first.events) first.pending first.number
  rw [first.ledger]
  exact agrees_step first.prior first.source.machine first.step
      (fun skipped _ => by rw [skipped] at recorded; contradiction) (agree first.prior first.source)

/-- If the ledger survives up to the next call, every descriptor through the earlier
writer is still taken when the kernel chooses the next reader. -/
theorem PipeReturn.ordered_of_agreement (agree : SourceAgreement) {a b g h t s}
    (first : PipeReturn a g t) (next : PipeReturn b h s) {rd wr rd' wr'}
    (one : Pid1Prov.ForkPairReply first.before first.after_ a.fildes.toNat rd wr)
    (two : Pid1Prov.ForkPairReply next.before next.after_ b.fildes.toNat rd' wr')
    (same : pid1FdLedger next.history = pid1FdLedger g) : wr < rd' := by
  obtain ⟨_,tbl,_,found,pair⟩ := one.tables
  obtain ⟨task,taskAt,table⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,_,parent,_,alloc⟩ := two.tables
  obtain ⟨parentTask,taskBefore,tableBefore⟩ := Option.bind_eq_some_iff.mp parent
  obtain ⟨_,_,read,_⟩ := alloc.choice
  have free := ledgerNone_of_unoccupied (agree next.prior next.source)
    taskBefore tableBefore (lowestFree_spec read).1
  rw [same] at free
  have after := first.postAgrees_of_agreement agree
  exact Nat.lt_of_not_ge fun le => ledgerSome_of_occupied after
    taskAt table (pair.occupiedThrough _ le) free

theorem PipeReturn.ordered (frame : Pid1FdsFrame) {a b g h t s}
    (first : PipeReturn a g t) (next : PipeReturn b h s) {rd wr rd' wr'}
    (one : Pid1Prov.ForkPairReply first.before first.after_ a.fildes.toNat rd wr)
    (two : Pid1Prov.ForkPairReply next.before next.after_ b.fildes.toNat rd' wr')
    (same : pid1FdLedger next.history = pid1FdLedger g) : wr < rd' :=
  PipeReturn.ordered_of_agreement (agreesAt frame) first next one two same

theorem PipeReturn.ledgerFile {which h s} (ret : PipeReturn which h s) (fd : Nat) :
    pid1FdLedger h fd = descriptorFile? ret.after_ pid1 fd := by
  obtain ⟨_,reply⟩ := fdReply_of_pipe2 (answers := ret.answers) (u := ret.after_) (es := ret.events) ret.pending ret.number
  rw [ret.ledger,pid1FdLedger_snoc_call reply]

/-- An allocation only writes the eight bytes starting at its own buffer. -/
theorem PipeReturn.keepWord {which h s} (ret : PipeReturn which h s) {addr fd : Nat}
    (range : 0x451080 ≤ addr ∧ addr + 4 ≤ 0x451098)
    (apart : addr + 4 ≤ which.fildes.toNat ∨ which.fildes.toNat + 8 ≤ addr)
    (word : WordAt ret.before addr fd) : WordAt s addr fd := by
  intro j lt
  have small : j < 4 := by simpa only [leBytes_length] using lt
  have tagged := fd_pipes range.1 range.2 j small
  change Control.gateByte s _ = _
  rw [ret.words _ tagged, pipe2_keeps ret.source ret.step ret.pending ret.number _ tagged]
  · exact word j lt
  · rw [ret.buffer]; omega

/-- Existing pipe ends survive both a failed allocation and a successful allocation. -/
theorem PipeReturn.keepEnd_of_agreement (agree : SourceAgreement) {which h s} (ret : PipeReturn which h s)
    {fd f id} (slot : pid1FdLedger ret.history fd = some f) (target : f.target = .pipe id) :
    ∃ f', pid1FdLedger h fd = some f' ∧ f'.target = .pipe id ∧ f'.status = f.status := by
  obtain ⟨_,reply⟩ := fdReply_of_pipe2 (answers := ret.answers) (u := ret.after_) (es := ret.events) ret.pending ret.number
  obtain ⟨c,_,_,_,_,_,_,_,eff⟩ := fdReply_effect ret.prior ret.source.machine ret.step reply
    (agree ret.prior ret.source)
  have eq := Task.Phase.syscall.inj ((Cleanup.phase_of_pending c).symm.trans (Cleanup.phase_of_pending ret.call))
  have pipe := eff.piped (by rw [eq,ret.number]; rfl)
  have kept {S : Nat → Prop} (same : Same S (pid1FdLedger ret.history)
      (pid1FdLedger (ret.history ++ [⟨ret.before,.reply ret.answers,ret.after_,ret.events⟩]))) (mem : ¬ S fd) :
      ∃ f', pid1FdLedger h fd = some f' ∧ f'.target = .pipe id ∧ f'.status = f.status := by
    obtain ⟨g,hit,status,kept⟩ := (same fd mem).2 f slot
    exact ⟨g,ret.ledger ▸ hit,(kept.eq ⟨by rw [target]; nofun, by rw [target]; nofun,
      by rw [target]; nofun⟩).trans target,status⟩
  rcases pipe with ⟨_,same⟩ | ⟨_,rd,wr,_,_,_,_,r,_,w,_,_,_,_,_,_,_,same⟩
  · exact kept same not_false
  · exact kept same (by rintro (rfl | rfl) <;> simp_all)

theorem PipeReturn.keepEnd (frame : Pid1FdsFrame) {which h s} (ret : PipeReturn which h s)
    {fd f id} (slot : pid1FdLedger ret.history fd = some f) (target : f.target = .pipe id) :
    ∃ f', pid1FdLedger h fd = some f' ∧ f'.target = .pipe id ∧ f'.status = f.status :=
  PipeReturn.keepEnd_of_agreement (agreesAt frame) ret slot target

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
