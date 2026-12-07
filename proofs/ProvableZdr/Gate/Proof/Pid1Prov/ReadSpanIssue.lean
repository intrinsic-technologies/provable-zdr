import ProvableZdr.Gate.Proof.Pid1Prov.IssueAll
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Pid1Prov.ReadArguments
import ProvableZdr.Gate.Proof.Pid1Prov.IssueWireRead
import ProvableZdr.Gate.Proof.Pid1Prov.LoopLocal
import ProvableZdr.Gate.Proof.Pid1Prov.OutputRead
import ProvableZdr.Gate.Proof.Pid1Prov.IssueComplete
import ProvableZdr.Gate.Proof.Pid1Prov.LocalBufferRows
import ProvableZdr.Gate.Proof.Pid1Prov.MarkerRead
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateCallsIssue
import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Census.Prov.CleanupFrames
import ProvableZdr.Gate.Census.Prov.RootStack
import ProvableZdr.Gate.Census.Prov.RootCheck
import ProvableZdr.Gate.Census.Step
import ProvableZdr.Gate.Census.StackAligned
import ProvableZdr.Gate.Census.FrameTable
import ProvableZdr.Gate.Contracts.Reply.PacketEntry
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.CallSetup.ReverseData
import ProvableZdr.Gate.Proof.Dispatcher
import ProvableZdr.Gate.Proof.ReleaseSites

/-! PID 1's read wrapper at `0x4000ce` only reads into its BSS.

The facts were moved here from `Sub.HandlerWalks.ReadRanges`, which now imports this module,
so that the history induction can use them below `Machine.Extra.IoFormationSource`.
`KernelStop.waitArgs` uses the saved-entry form for a vsock receive. -/

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs X86.UserProcess
open CallSetup Census Census.Prov Receive

/-- The byte range `[a, a+n)` ends in user space and lies in PID 1's BSS. It has the same
body as `Sub.HandlerWalks.ReadSpan`. -/
def BssSpan (a n : Nat) : Prop :=
  a + n ≤ AddressSpace.userAddressLimit ∧ ∀ i < n, Pid1BssAddress (a+i)

/-- The read operands of the `syscall` at the current instruction. -/
abbrev IssueBssSpan (s : KernelState) :=
  let args := Engine.syscallArguments (ThreadContext.capture s)
  BssSpan args.arg2.toNat args.arg3.toNat

theorem bssSpan_of_bounds {a len : Nat} (lo : 0x408000 ≤ a) (hi : a + len ≤ 0x408000 + 0x14c728) :
    BssSpan a len := by
  refine ⟨by change a + len ≤ 2^47 - 4096; omega,?_⟩
  intro j hj
  unfold Pid1BssAddress
  omega

private theorem wire_span {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce) (caller : wireReadCaller h) : IssueBssSpan s := by
  have past : PriorTransfers h := src.extra.transfers
  have machines : ∀ e ∈ h, MachineInv e.before := src.prefixMachine
  have archive := sourceFrameArchive src
  let wrapper := (0x4000ce,Wrappers.pre4000ce)
  obtain ⟨_,⟨f,head,_,_,_,keep⟩,values⟩ :=
    callerAtIssue (b := wrapper) (by decide +kernel) (by decide) inv past machines on (by rw [pc]; rfl)
  obtain ⟨_,top,which⟩ := caller
  cases Option.some.inj (top.symm.trans head)
  have main : f.edge.before.RIP.toNat ∈ [0x400ab7,0x4009e9,0x400a4b,0x400b79,0x400ceb] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ which))
  obtain ⟨g,stack,slot,root,rsp⟩ := mainCallerFrames inv past archive head main
  obtain ⟨pre,_,prior,_,_,sel,_,frames⟩ :=
    (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.beforeCaller)
      inv past archive head
  have present : pre ≠ [] := by intro eq; rw [stack,eq] at frames; cases frames
  have side : ∃ header : Bool, f.edge.before.RIP.toNat = if header then ReleasePC.headerRead else ReleasePC.bodyRead := by
    rcases List.mem_cons.mp which with h | b
    · exact ⟨true,h⟩
    · exact ⟨false,List.mem_singleton.mp b⟩
  obtain ⟨header,pos⟩ := side
  have inLoop : f.edge.before.RIP.toNat ∈ (if header then [ReleasePC.headerLoop,ReleasePC.headerRead]
      else [ReleasePC.bodyLoop,ReleasePC.bodyRead]) := by cases header <;> rw [pos] <;> decide
  obtain ⟨part,base,copied,ch,partPC,cur,_,baseAt,_,args⟩ :=
    (prior.endpoint.refined.wire present).readLoop header sel inLoop
  obtain ⟨_,ptr,len⟩ := args (pos.trans partPC.symm)
  have si : s.regValue .rsi = f.edge.before.regValue .rsi := (values .rsi).trans (keep .rsi (by decide))
  have dx : s.regValue .rdx = f.edge.before.regValue .rdx := (values .rdx).trans (keep .rdx (by decide))
  change BssSpan (s.regValue .rsi).toNat (s.regValue .rdx).toNat
  rw [si,dx,ptr,len]
  have remaining := cur.remaining
  cases part with
  | header =>
    change base = (f.edge.before.regValue .rsp).toNat + 8 at baseAt
    rw [rsp] at baseAt
    change base = 0x44bfa8 at baseAt
    subst base
    change copied.size < 8 at remaining
    change BssSpan (0x44bfa8 + copied.size) (8 - copied.size)
    apply bssSpan_of_bounds <;> omega
  | body t n =>
    change base = 0x4510c0 at baseAt
    subst base
    have limit := Pid1Entries.State.Calls.lengthOk_bound (cur.header t n rfl).1
    change copied.size < n at remaining
    change BssSpan (0x4510c0 + copied.size) (n - copied.size)
    apply bssSpan_of_bounds <;> omega

private theorem fixed_span {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat ∈ [0x4005ab,0x400a4b,0x4038d7,0x403954]) :
    IssueBssSpan s := by
  unfold IssueBssSpan
  dsimp only
  obtain ⟨f,head,_,ptr,len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  obtain ⟨g,other,which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_,_,prior,before,sel⟩ := atTopCaller inv src head
  have vis := Control.activeContext sel.1 sel.2
  have archive := sourceFrameArchive src
  rcases List.mem_cons.mp which with heartbeat | others
  · have buf := heartbeatLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [heartbeat]; decide)
    change f.edge.before.regValue .r14 = f.edge.before.regValue .rsp + 7 at buf
    obtain ⟨pre,v,atRead,earlier,history,readSel,aligned,stack⟩ :=
      (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.beforeCaller)
        inv src.extra.transfers archive head
    obtain ⟨g,tail,shape,outer⟩ := heartbeatCaller_of_rows checkedRootRows checkedRootContinuations
      atRead earlier history readSel heartbeat
    have outerHead : (callStack pre).head? = some g := by rw [shape]; rfl
    obtain ⟨b,rest,gs,bs,_⟩ := mainCallerFrames atRead earlier history outerHead (by rw [outer]; decide)
    change AlignedAtSpec (FrameTable.frameOf f.edge.before.RIP.toNat) _ _ at aligned
    have spec : FrameTable.frameOf f.edge.before.RIP.toNat = .rel 0xffffffffffffffe8 .shared := by rw [heartbeat]; decide +kernel
    rw [spec] at aligned
    obtain ⟨g',_,other,sp,_,_,_,_⟩ := aligned
    obtain ⟨rfl,_⟩ := List.cons.inj (other.symm.trans shape)
    change f.edge.before.regValue .rsp = _ at sp
    rw [gs] at sp
    rw [heartbeat] at ptr len
    change _ = f.edge.before.regValue .r14 at ptr
    change _ = 1 at len
    rw [ptr,len,buf,sp]
    exact bssSpan_of_bounds (by decide) (by decide)
  rcases List.mem_cons.mp others with eof | phase
  · have buf := markerEofLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [eof]; decide)
    change f.edge.before.regValue .rbx = f.edge.before.regValue .rsp + 8 at buf
    obtain ⟨g,stack,fs,gs,sp⟩ :=
      mainCallerFrames
        inv src.extra.transfers archive head (by rw [eof]; decide)
    rw [eof] at ptr len
    change _ = f.edge.before.regValue .rbx at ptr
    change _ = 1 at len
    rw [ptr,len,buf,sp]
    exact bssSpan_of_bounds (by decide) (by decide)
  · have sites : ∀ n ∈ [0x4038d7,0x403954], 0x4011b1 ≤ n ∧ n ≤ 0x4057e4 ∧
        FrameTable.frameOf n = .rel 0xfffffffffffff9d8 .phase ∧ readBufferReg n = .r13 := by decide +kernel
    obtain ⟨lo,hi,frame,reg⟩ := sites _ phase
    have fixed : f.edge.before.regValue .rsp = BitVec.ofNat 64 Control.phaseSP :=
      BitVec.toNat_inj.mp (prior.endpoint.refined.machine.dispatcher.stack _ vis (.inl ⟨lo,hi⟩))
    have bounds : f.edge.before.regValue .r13 = f.edge.before.regValue .rsp + 0x1e0 ∧
        (Engine.syscallArguments (ThreadContext.capture s)).arg3.toNat ≤ 1024 := by
      rcases List.mem_cons.mp phase with status | discard
      · exact ⟨statusLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [status]; decide),
          by rw [len,status]; change 1 ≤ 1024; decide⟩
      · have here := List.mem_singleton.mp discard
        exact ⟨discardLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [here]; decide),
          by rw [len,here]; change 1024 ≤ 1024; decide⟩
    rw [ptr,reg,bounds.1,fixed]
    apply bssSpan_of_bounds (by decide)
    have len := bounds.2
    change 0x447bb0 + _ ≤ _
    omega

private theorem marker_span {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = 0x4009e9) : IssueBssSpan s := by
  unfold IssueBssSpan
  dsimp only
  obtain ⟨f,head,_,ptr,len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  obtain ⟨g,other,which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_,_,prior,before,sel⟩ := atTopCaller inv src head
  obtain ⟨limit,endOfBuffer⟩ := markerReadExtent prior before (Control.activeContext sel.1 sel.2) which
  obtain ⟨g,stack,fs,gs,sp⟩ := mainCallerFrames inv src.extra.transfers (sourceFrameArchive src) head (by rw [which]; decide)
  rw [which] at ptr len
  change _ = f.edge.before.regValue .r15 at ptr
  change _ = f.edge.before.regValue .rbx at len
  change (f.edge.before.regValue .rbx).toNat ≤ 16 at limit
  change f.edge.before.regValue .r15 + f.edge.before.regValue .rbx = f.edge.before.regValue .rsp + 32 at endOfBuffer
  rw [sp] at endOfBuffer
  have shifted := congrArg (fun word => word - f.edge.before.regValue .rbx) endOfBuffer
  simp only [BitVec.add_sub_cancel] at shifted
  have p := congrArg BitVec.toNat shifted
  change (f.edge.before.regValue .r15).toNat = ((0x44bfc0 : BitVec 64) - f.edge.before.regValue .rbx).toNat at p
  rw [BitVec.toNat_sub_of_le (by change (f.edge.before.regValue .rbx).toNat ≤ 0x44bfc0; omega)] at p
  change _ = 0x44bfc0 - _ at p
  rw [ptr,len]
  apply bssSpan_of_bounds <;> omega

/-- All eight direct callers use buffers wholly inside the gate's writable segment.
The output caller can select a prefix of the reply record or the discard array. -/
theorem issueReadSpan {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce) : IssueBssSpan s := by
  obtain ⟨f,head,calls,ptr,len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  have callers : ∀ n ∈ gateDirectSources 0x4000c0,
      n ∈ [ReleasePC.headerRead,ReleasePC.bodyRead] ∨ n ∈ [0x4005ab,0x400a4b,0x4038d7,0x403954] ∨
      n = 0x4009e9 ∨ n = 0x405781 := by decide +kernel
  rcases callers _ calls with wire | fixed | marker | output
  · exact wire_span inv src on pc ⟨f,head,wire⟩
  · exact fixed_span inv src on pc ⟨f,head,fixed⟩
  · exact marker_span inv src on pc ⟨f,head,marker⟩
  · obtain ⟨_,_,prior,before,sel⟩ := atTopCaller inv src head
    have limits := outputReadExtent_of_spill outputSpill prior before (Control.activeContext sel.1 sel.2) output
    rw [output] at ptr len
    change _ = f.edge.before.regValue .rbp at ptr
    change _ = f.edge.before.regValue .r13 at len
    unfold IssueBssSpan
    dsimp only
    rw [ptr,len]
    change OutputExtent (f.edge.before.regValue .rbp) (f.edge.before.regValue .r13) at limits
    rcases limits with ⟨p,n⟩ | ⟨lo,hi⟩
    · rw [p,n]; exact bssSpan_of_bounds (by decide) (by decide)
    · apply bssSpan_of_bounds <;> omega

/-- Recover the issue instruction of PID 1's pending or blocked `read`. Completion of
another task and a retry preserve the entry's captured syscall arguments. -/
theorem savedReadSpan {h s w entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (saved : Contracts.Reply.SavedEntry s entry) (number : (Engine.syscallNumber entry.context).toNat = 0) :
    BssSpan (Engine.syscallArguments entry.context).arg2.toNat (Engine.syscallArguments entry.context).arg3.toNat := by
  obtain ⟨pre,e,tail,interval⟩ := Contracts.Reply.entry_interval inv.reached saved
  obtain ⟨task,found,phase⟩ := saved
  obtain ⟨v,snapshot⟩ := inv.prefix pre.length e (by simp [interval.split])
  have prior : Invariant installed pre e.before v := by simpa [interval.split] using snapshot
  have before := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.LoopLocal ProvableZdr.Gate.Proof.Pid1Prov.earlierSource) src interval.split
  have measured : Coverage.MeasuredEntry entry := by
    rcases phase with pending | ⟨w,blocked⟩
    · exact src.machine.pid1Ctx.pending found pending
    · exact src.machine.pid1Ctx.blocked found blocked
  obtain ⟨site,rip,regs,_⟩ := measured
  have sites : ∀ x ∈ Coverage.syscallRows, x.2 = 0 → x.1 = 0x4000ce := by decide +kernel
  have atRead : site = 0x4000ce := BitVec.toNat_inj.mp (sites _ regs.row number)
  obtain ⟨ip,record,origin⟩ := interval.issuedSaved prior before.machine
  have ipEq : ip = site := (BitVec.add_left_inj (2 : BitVec 64)).mp (origin.symm.trans rip)
  obtain ⟨inputs,decision,selected,pc⟩ := parentInstruction_source record
  have where_ := pc.trans (ipEq.trans atRead)
  obtain ⟨issued,en,row,phase,operands,_⟩ := stepSpec_of_syscall (pc := 0x4000ce) (by decide +kernel)
    prior selected where_ (decision ▸ interval.step)
  obtain ⟨t,hit,pending | ⟨_,blocked⟩⟩ := interval.after
  all_goals cases Option.some.inj (row.symm.trans hit)
  · cases Task.Phase.syscall.inj (phase.symm.trans pending)
    rw [operands.arguments]
    exact issueReadSpan prior before selected where_
  · rw [phase] at blocked; cases blocked

/-- The pending `read` of PID 1 being executed: the form used where the history
induction installs a vsock receive wait. -/
theorem pendingReadSpan {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (c : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber c.entry.context = 0) :
    BssSpan (Engine.syscallArguments c.entry.context).arg2.toNat (Engine.syscallArguments c.entry.context).arg3.toNat :=
  savedReadSpan inv src ⟨c.task,(pendingSyscall_lookup c).2.1,.inl (pendingSyscall_lookup c).2.2⟩ (by rw [number]; rfl)

end ProvableZdr.Gate.Proof.Pid1Prov
