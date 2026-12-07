import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainSteps
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainNoChild
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainCollect
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkCalm
import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Proof.FaithfulPrefix
import ProvableZdr.Gate.Proof.Machine.EngineOccupied
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Extra.BlockPause
import ProvableZdr.Gate.Proof.Machine.Extra.BlockedOperands
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecStdio
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPrefix
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRunProgress
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap
import ProvableZdr.Gate.Proof.Machine.Extra.ExitNotify
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReply
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadFinish
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReceiveStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Machine.Extra.ResumeSafe
import ProvableZdr.Gate.Proof.Machine.Extra.ScheduleSafe
import ProvableZdr.Gate.Proof.Machine.Extra.SendStop
import ProvableZdr.Gate.Proof.Machine.Extra.StartupReplies
import ProvableZdr.Gate.Proof.Machine.Fields.ChildCallSteps
import ProvableZdr.Gate.Proof.Machine.Fields.ChildFds
import ProvableZdr.Gate.Proof.Machine.Fields.DefaultActions
import ProvableZdr.Gate.Proof.Machine.Fields.EngineSockets
import ProvableZdr.Gate.Proof.Machine.Fields.Fds.Steps
import ProvableZdr.Gate.Proof.Machine.Fields.File7.Steps
import ProvableZdr.Gate.Proof.Machine.Fields.IoctlPending
import ProvableZdr.Gate.Proof.Machine.Fields.Masks
import ProvableZdr.Gate.Proof.Machine.Fields.PeerPages
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1Ctx
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1Stack
import ProvableZdr.Gate.Proof.Machine.Fields.Procs
import ProvableZdr.Gate.Proof.Machine.Fields.Seccomp
import ProvableZdr.Gate.Proof.Machine.Fields.Sockets
import ProvableZdr.Gate.Proof.Machine.Fields.Timers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkDescriptors
import ProvableZdr.Gate.Proof.Machine.ModelFiles
import ProvableZdr.Gate.Proof.Machine.Pid1Calls
import ProvableZdr.Gate.Proof.Machine.Quiet.RestAttempt
import ProvableZdr.Gate.Proof.Machine.Quiet.RestKill
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Proof.Machine.Quiet.RestNetwork
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOverflow
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Clock
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Pipes
import ProvableZdr.Gate.Proof.Machine.Quiet.RestWire
import ProvableZdr.Gate.Proof.Machine.Quiet.RunSafe
import ProvableZdr.Gate.Proof.Machine.Quiet.UnixStreamWait
import ProvableZdr.Gate.Proof.Machine.QuietCount
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.TransferCoverage
import ProvableZdr.Gate.Proof.Pid1Prov.CleanupReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.ForkIssue
import ProvableZdr.Gate.Proof.Pid1Prov.IncomingChild
import ProvableZdr.Gate.Proof.Pid1Prov.KillReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransferSource
import ProvableZdr.Gate.Proof.Pid1Prov.ReadReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector
import ProvableZdr.Gate.Proof.QuietCore
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Sub.ChildEngineCalls.FileReply
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationClosed
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherFileRows
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOtherPermitted
import ProvableZdr.Gate.Proof.Sub.ChildSetup.Step
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalkCore
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Proof.Crypto.Memory
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainSite` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.Proof.Census ProvableZdr.Gate.Proof.WriteCensus
open ProvableZdr.Gate.Proof.Sub.Kept ProvableZdr.Gate.Proof.Launch ProvableZdr.Gate.CryptoBridge X86Proofs.Lift
open ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch (Active Outcome Silent CallStep Checks PostForkCalls Prepare headerAt headerAt_snoc blocked_outcome pending_outcome)
open ProvableZdr.Gate.Proof.Pid1Entries (quietPC enterSite_none_of_quiet enterSite_none_of_unselected siteAt_snoc_none)
/-- The body of a wrapper called at `c`: `fork`, `close`, `clock_nanosleep`, `kill`, `wait4`,
`read`; and `memset`. -/
def sys39 (c : Nat) : Span := ⟨0x400200, 0x400216, [c]⟩

def sys3 (c : Nat) : Span := ⟨0x400220, 0x400234, [c]⟩

def syse6 (c : Nat) : Span := ⟨0x400330, 0x40034b, [c]⟩

def sys3e (c : Nat) : Span := ⟨0x400280, 0x400297, [c]⟩

def sys3d (c : Nat) : Span := ⟨0x400260, 0x400272, [c]⟩

def sys0 (c : Nat) : Span := ⟨0x4000c0, 0x4000d0, [c]⟩

def memsetAt (c : Nat) : Span := ⟨0x4066d0, 0x406714, [c]⟩

/-- From the fork call to the end of either read loop. -/
def ForkOn : Row where
  anchors := [.at 0x4037a5]
  live := [sys39 0x4037a5, ⟨0x4037aa, 0x40398b, []⟩, sys3 0x4037d9, sys3 0x4037fd, sys3 0x403821,
    syse6 0x403849, sys3e 0x403860, sys3d 0x403895, sys0 0x4038d7, memsetAt 0x40390a, sys0 0x403954,
    ⟨0x405734, 0x4057ce, []⟩, sys0 0x405781, ⟨0x405cea, 0x405cee, []⟩]

/-- From the kill call to the `memset` call: `kill`, `wait4`, the marker read. -/
def KillW : Row where
  anchors := [.at 0x40385d]
  live := [⟨0x403860, 0x40390a, []⟩, sys3e 0x403860, sys3d 0x403895, sys0 0x4038d7]

/-- Across the `memset` of the scratch buffer: the three locals the join reads. -/
def Mem2 : Row where
  anchors := [.at 0x403902]
  live := [.at 0x40390a, memsetAt 0x40390a, .at 0x403910]
  bytes := [(0x447ac4, 0x447ac8), (0x447b98, 0x447ba0), (0x447ba8, 0x447bb0)]
  byHand := [0x406704, 0x406709, 0x40670f]

/-- The branch on the marker count. -/
def Split : Row where
  anchors := [.at 0x403910]
  live := [⟨0x403917, 0x403928, []⟩, .at 0x40392e, .at 0x405734]

/-- The read loop of the marker path, which discards the output. -/
def PathA : Row where
  anchors := [.at 0x40392e]
  live := [⟨0x40393a, 0x40398b, []⟩, sys0 0x403954, ⟨0x405cea, 0x405cec, []⟩]

/-- The read loop of the output path, which fills the record. -/
def PathB : Row where
  anchors := [.at 0x405734]
  live := [⟨0x405736, 0x4057ce, []⟩, sys0 0x405781, .at 0x405cee]

/-- `rbx`, the session base, from the tag store to the branch on the marker count. -/
def Bx : Row where
  anchors := [.at 0x402c02]
  live := [⟨0x402c0c, 0x402d1b, []⟩, ⟨0x4032c7, 0x403415, []⟩, ⟨0x4036a8, 0x403928, []⟩,
    ⟨0x400100, 0x400117, [0x402c16]⟩, ⟨0x400100, 0x400117, [0x402c2e]⟩, ⟨0x400100, 0x400117, [0x402c3f]⟩,
    ⟨0x4066d0, 0x406714, [0x402c62]⟩, ⟨0x400160, 0x400170, [0x403379]⟩, ⟨0x400220, 0x400234, [0x403409]⟩,
    ⟨0x400310, 0x40032a, [0x4036db]⟩, sys39 0x4037a5, sys3 0x4037d9, sys3 0x4037fd, sys3 0x403821,
    syse6 0x403849, sys3e 0x403860, sys3d 0x403895, sys0 0x4038d7, memsetAt 0x40390a]
  regs := [.rbx]

/-- `r15`, the record pointer, from its `lea` to the store that spills it. -/
def R15 : Row where
  anchors := [.at 0x403764]
  live := [⟨0x40376b, 0x4038a3, []⟩, sys39 0x4037a5, sys3 0x4037d9, sys3 0x4037fd, sys3 0x403821,
    syse6 0x403849, sys3e 0x403860, sys3d 0x403895]
  regs := [.r15]

/-- The record from the fork call to the end of the marker path and to the head of the output
path. The five stores through `rbx` (the child's tid, the three fd slots, the deadline word) and
the three `rep stos` of the `memset` are by hand: the provenance table gives their pointers no
fixed object. -/
def RecA : Row where
  anchors := [.at 0x4037a5]
  live := [sys39 0x4037a5, ⟨0x4037aa, 0x40398b, []⟩, sys3 0x4037d9, sys3 0x4037fd, sys3 0x403821,
    syse6 0x403849, sys3e 0x403860, sys3d 0x403895, sys0 0x4038d7, memsetAt 0x40390a, sys0 0x403954,
    .at 0x405734, ⟨0x405cea, 0x405cec, []⟩]
  bytes := recordBytes
  byHand := [0x4037bc, 0x4037ca, 0x4037ee, 0x403812, 0x403874, 0x406704, 0x406709, 0x40670f]

/-- Every span of `small` lies in a span of `big` with the same CALL sites. -/
def covers (big small : List Span) : Bool :=
  small.all fun p => big.any fun q => decide (q.lo ≤ p.lo) && decide (p.hi ≤ q.hi) && (q.chain == p.chain)

theorem on_covered {big small : List Span} (ok : covers big small = true) {h : List Edge}
    {ctx : ThreadContext} (on : ∃ p ∈ small, onSpan h ctx p) : ∃ q ∈ big, onSpan h ctx q := by
  obtain ⟨p, mem, lo, hi, chain⟩ := on
  obtain ⟨q, listed, cond⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok p mem)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cond
  exact ⟨q, listed, Nat.le_trans cond.1.1 lo, Nat.le_trans hi cond.1.2, cond.2 ▸ chain⟩

/-- The PCs at which PID 1 enters a site. -/
def headerPCs : List Nat :=
  ReleasePC.failHeaders ++ [ReleasePC.readFrame, ReleasePC.attest, ReleasePC.document, ReleasePC.load,
    ReleasePC.weights, ReleasePC.ready, ReleasePC.readyAES, ReleasePC.requestOrEnd, ReleasePC.launch,
    ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock, ReleasePC.replySeal, ReleasePC.replyAES,
    ReleasePC.launchReturn, ReleasePC.cleanup, ReleasePC.overflowCleanup]

theorem quiet_of_not_header {n : Nat} (out : n ∉ headerPCs) : quietPC n = true := by
  have a : ReleasePC.failHeaders.contains n = false :=
    Bool.eq_false_iff.mpr fun c => out (List.mem_append_left _ (List.contains_iff_mem.mp c))
  have b : [ReleasePC.readFrame, ReleasePC.attest, ReleasePC.document, ReleasePC.load,
      ReleasePC.weights, ReleasePC.ready, ReleasePC.readyAES, ReleasePC.requestOrEnd, ReleasePC.launch,
      ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock, ReleasePC.replySeal, ReleasePC.replyAES,
      ReleasePC.launchReturn, ReleasePC.cleanup, ReleasePC.overflowCleanup].contains n = false :=
    Bool.eq_false_iff.mpr fun c => out (List.mem_append_right _ (List.contains_iff_mem.mp c))
  unfold quietPC
  rw [a, b]
  rfl

theorem header_bounds : ∀ n ∈ headerPCs, 0x400000 ≤ n ∧ n < 0x407000 := by decide

/-- No span holds a site header other than the fork call. -/
def headerFree (l : List Span) : Bool :=
  l.all fun p => headerPCs.all fun n => !(decide (p.lo ≤ n) && decide (n ≤ p.hi)) || n == 0x4037a5

theorem ForkOn_headers : headerFree (ForkOn.live ++ ForkOn.anchors) = true := by decide +kernel

theorem fork_header {s : KernelState} (sel : Control.selected s) (ip : s.RIP = 0x4037a5) :
    enterSite s = some .launch := by
  obtain ⟨cur, user⟩ := sel
  unfold enterSite
  simp only [cur, user, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
  rw [ip]
  rfl

theorem header_fork {h : List Edge} {s : KernelState} (sel : Control.selected s) (ip : s.RIP = 0x4037a5) :
    siteAt h s = .launch ∧ headerAt h s = some 0x4037a5 := by
  have entered := fork_header sel ip
  constructor
  · simp [siteAt, entered]
  · simp [headerAt, entered, ip]

/-- Since the fork call PID 1 has entered no other site. -/
theorem site_since (forkOn : RowHolds ForkOn) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : InvSrc h s w) {ctx : ThreadContext} (here : Here s ctx)
    (on : ∃ p ∈ ForkOn.live, onSpan h ctx p) (clear : enterSite s = none) :
    siteAt h s = .launch ∧ ¬ Prepare h s := by
  suffices both : siteAt h s = .launch ∧ headerAt h s = some 0x4037a5 by
    refine ⟨both.1, fun prep => ?_⟩
    have same := both.2.symm.trans prep
    exact absurd (Option.some.inj same) (by decide)
  refine since_hist (r := ForkOn) rfl
    (J := fun h s => enterSite s = none → siteAt h s = .launch ∧ headerAt h s = some 0x4037a5)
    inv (forkOn inv ctx here on) ?_ ?_ clear
  · intro h0 s0 u0 i0 es0 w0 w1 inv0 sel0 anchor step0 inv1 calm
    obtain ⟨p, mem, lo, hi, _⟩ := anchor
    change p.lo ≤ s0.RIP.toNat at lo
    change s0.RIP.toNat ≤ p.hi at hi
    simp only [ForkOn, List.mem_cons, List.not_mem_nil, or_false] at mem
    subst mem
    have ip : s0.RIP = 0x4037a5 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
    obtain ⟨site, hdr⟩ := header_fork (h := h0) sel0 ip
    exact ⟨(siteAt_snoc_none (h := h0) (e := ⟨s0, .run i0, u0, es0⟩) calm).trans site,
      (headerAt_snoc (by rw [calm]; rfl)).trans hdr⟩
  · intro h1 x wa wb ia ib stay prev calm
    obtain ⟨sx, dx, ux, ex⟩ := x
    suffices before : siteAt h1 sx = .launch ∧ headerAt h1 sx = some 0x4037a5 by
      exact ⟨(siteAt_snoc_none (h := h1) (e := ⟨sx, dx, ux, ex⟩) calm).trans before.1,
        (headerAt_snoc (by rw [calm]; rfl)).trans before.2⟩
    by_cases quietB : enterSite sx = none
    · exact prev quietB
    have sel : Control.selected sx :=
      Classical.byContradiction fun off => quietB (enterSite_none_of_unselected off)
    have loud : sx.RIP.toNat ∈ headerPCs :=
      Classical.byContradiction fun out => quietB (enterSite_none_of_quiet (quiet_of_not_header out))
    obtain ⟨lo, hi⟩ := header_bounds _ loud
    have reached := Census.gate_reached_of_gateInstruction (ia.endpoint.refined.machine.gateAt sel lo hi)
    obtain ⟨p, mem, plo, phi, _⟩ := stay _ (here_capture sel) reached
    change p.lo ≤ sx.RIP.toNat at plo
    change sx.RIP.toNat ≤ p.hi at phi
    have one := List.all_eq_true.mp (List.all_eq_true.mp ForkOn_headers p mem) _ loud
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_iff_eq] at one
    rcases one with (no | no) | same
    · exact (no plo).elim
    · exact (no phi).elim
    · exact header_fork sel (BitVec.toNat_inj.mp same)

/-- While PID 1 carries a call issued on a row inside `ForkOn`, it is at the launch site and past
the prepare code. -/
theorem site_carried (forkOn : RowHolds ForkOn) {l : List Span} (inside : covers ForkOn.live l = true)
    {h : List Edge} {s : KernelState} {w : Cursor} (inv : InvSrc h s w)
    (stay : ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true → ∃ p ∈ l, onSpan h ctx p)
    {task : Task} {entry : SyscallEntry} (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry)
    (reached : ReleasePC.reached (Pid1Prov.savedIssueContext entry).RIP.toNat = true) :
    siteAt h s = .launch ∧ ¬ Prepare h s := by
  have here : Here s (Pid1Prov.savedIssueContext entry) := .inr ⟨task, entry, found, carries, rfl⟩
  refine site_since forkOn inv here (on_covered inside (stay _ here reached)) ?_
  exact enterSite_none_of_unselected fun sel => Sub.Pid1Stack.noCarries_of_selected sel found carries

/-- Only the silence of each observed post-fork call is needed by the child drain. -/
def PostForkSilent : Prop :=
  ∀ {h s w d u es c i q}, InvSrc h s w → siteAt h s = .launch ∧ ¬Prepare h s →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 →
    Active h i q → Silent h ⟨s,d,u,es⟩ c i q

variable {keys : Keys} {j r t : Nat}
/-- An accepted call that feeds the session nothing keeps the collection. -/
theorem Coll.kept {h : List Edge} {e : Edge} {q : Attempt} {f : Attempt → Attempt} {kill : Bool}
    (coll : Coll h keys j r t q) (o : Outcome h e t f none kill) : Coll (h ++ [e]) keys j r t (f q) :=
  ⟨by rw [o.session_kept]; exact coll.phase, active_after o coll.active⟩

/-- An edge on which every call of PID 1 is still in progress keeps the collection. -/
theorem Coll.pending {h : List Edge} {e : Edge} {q : Attempt} (coll : Coll h keys j r t q)
    (calls : ∀ c, e.call = some c → c.tid = pid1 → Silent h e c t q ∧ c.result = none ∧
      (c.nr ∈ [0, 3, 57, 61, 230, 293] ∨ Checks (monAt installed h) e c q)) :
    Coll (h ++ [e]) keys j r t q := by
  cases call : e.call with
  | none => exact coll.peer fun c hc => by rw [call] at hc; cases hc
  | some c =>
    by_cases parent : c.tid = pid1
    · obtain ⟨silent, result, kind⟩ := calls c call parent
      rcases kind with number | checks
      · exact coll.kept (pending_outcome silent number result)
      · exact coll.kept (blocked_outcome silent checks result)
    · exact coll.peer fun c' hc => by
        rw [call] at hc
        cases hc
        exact parent

/-- The anchor step of a "since" fact and the registers the row keeps from it. -/
theorem since_regs {r : Row} (plain : r.returns = []) {h : List Edge} {s : KernelState} {w : Cursor}
    {val : X86.Syntax.Reg → BitVec 64} (inv : InvSrc h s w) (since : r.Since h s val) :
    ∃ (h0 : List Edge) (s0 u0 : KernelState) (i0 : StepInputs) (es0 : List Event) (w0 : Cursor),
      InvSrc h0 s0 w0 ∧ Control.selected s0 ∧
      (∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture s0) p) ∧
      Engine.step P s0 (.run i0) = .next u0 es0 ∧ ∀ reg ∈ r.regs, val reg = u0.regValue reg := by
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, run0, sel0, anchored, regs, _, _, _⟩ := since
  have anchor := anchored_plain plain anchored
  obtain ⟨s0, d0, u0, es0⟩ := e0
  cases (show d0 = .run i0 from run0)
  exact ⟨h0, s0, u0, i0, es0, w0, (InvSrc.mk inv0 (by src_at)), sel0, anchor,
    reached_edge inv.reached ⟨s0, .run i0, u0, es0⟩ (by rw [split]; simp), regs⟩

/-- `rbx` is the session base from the tag store to the branch on the marker count. -/
theorem rbx_on (source : ReachedSource) (bx : RowHolds Bx) {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : InvSrc h s w) (sel : Control.selected s)
    (on : ∃ p ∈ Bx.live, onSpan h (ThreadContext.capture s) p) : s.regValue .rbx = 0x44e040 := by
  obtain ⟨h0, s0, u0, i0, es0, w0, inv0, sel0, anchor, step0, regs⟩ :=
    since_regs rfl inv (bx inv _ (here_capture sel) on)
  obtain ⟨p, mem, lo, hi, _⟩ := anchor
  change p.lo ≤ s0.RIP.toNat at lo
  change s0.RIP.toNat ≤ p.hi at hi
  simp only [Bx, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  have ip : s0.RIP = 0x402c02 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  have rbx : s0.regValue .rbx = 0x44e040 :=
    (Pid1Prov.prepStoreInputs_of_table (Pid1Prov.prepInv_of_source inv0.toInvariant (source inv0)) sel0).session
      (by rw [ip]; decide)
  obtain ⟨eff, _⟩ := F4011a0P06.row402c02.step inv0.endpoint.refined.machine sel0 ip step0
  have kept := kept_of_effect (d := .rcx) eff rfl
  exact (regs .rbx (by simp [Bx])).trans ((kept.regs .rbx (by decide)).trans rbx)

/-- `r15` is the record pointer from its `lea` to the store that spills it. -/
theorem r15_on (source : ReachedSource) (bx : RowHolds Bx) (r15 : RowHolds R15) {h : List Edge}
    {s : KernelState} {w : Cursor} (inv : InvSrc h s w) (sel : Control.selected s)
    (on : ∃ p ∈ R15.live, onSpan h (ThreadContext.capture s) p) : s.regValue .r15 = 0x5510f1 := by
  obtain ⟨h0, s0, u0, i0, es0, w0, inv0, sel0, anchor, step0, regs⟩ :=
    since_regs rfl inv (r15 inv _ (here_capture sel) on)
  obtain ⟨p, mem, lo, hi, _⟩ := anchor
  change p.lo ≤ s0.RIP.toNat at lo
  change s0.RIP.toNat ≤ p.hi at hi
  simp only [R15, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  have ip : s0.RIP = 0x403764 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  have rbx : s0.regValue .rbx = 0x44e040 := rbx_on source bx inv0 sel0
    ⟨⟨0x4036a8, 0x403928, []⟩, by simp [Bx], by change 0x4036a8 ≤ s0.RIP.toNat; rw [ip]; decide,
      by change s0.RIP.toNat ≤ 0x403928; rw [ip]; decide, List.nil_prefix⟩
  obtain ⟨eff, _⟩ := F4011a0P09.row403764.step inv0.endpoint.refined.machine sel0 ip step0
  have v : u0.regValue .r15 = s0.regValue .rbx + (0x1030b1 : BitVec 32).signExtend 64 := eff.writes
  refine (regs .r15 (by simp [R15])).trans ?_
  rw [v, rbx]
  decide

section
variable (source : ReachedSource) (zeroed : Zeroed) (prep : RowHolds Prep) (recA : RowHolds RecA)
include source zeroed prep recA
/-- On `RecA` the record is still the unstarted one. -/
theorem rec_on {h : List Edge} {s : KernelState} {w : Cursor} (inv : InvSrc h s w)
    (sel : Control.selected s) (on : ∃ p ∈ RecA.live, onSpan h (ThreadContext.capture s) p) :
    Rec s unstarted := by
  refine rec_of_holds (r := RecA) rfl record_Q ?_ inv (recA inv) sel on
  intro h0 s0 u0 i0 es0 w0 w1 inv0 sel0 anchor step0 inv1
  obtain ⟨p, mem, lo, hi, _⟩ := anchor
  change p.lo ≤ s0.RIP.toNat at lo
  change s0.RIP.toNat ≤ p.hi at hi
  simp only [RecA, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  have ip : s0.RIP = 0x4037a5 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  have before : Rec s0 unstarted := unstarted_on_prep source zeroed prep inv0 sel0
    ⟨⟨0x4036a8, 0x4037ad, []⟩, by simp [Prep], by change 0x4036a8 ≤ s0.RIP.toNat; rw [ip]; decide,
      by change s0.RIP.toNat ≤ 0x4037ad; rw [ip]; decide, List.nil_prefix⟩
  have rsp : s0.regValue .rsp = 0x4479d0 :=
    phaseRsp_eq inv0.endpoint.refined.machine sel0 ip (.inl (by decide))
  obtain ⟨_, _, _, frame⟩ := call_step F4011a0P09.step4037a5 W4011a0P09.write4037a5 (regs := []) rfl
    inv0 sel0 ip step0 (sp := 0x4479d0) (by rw [rsp]; rfl) (by decide)
  exact fun k hk => (frame _ (.inr (by omega))).trans (before k hk)

end
/-- The bytes the monitor reads from PID 1's memory are the bytes at those addresses. -/
theorem memory_bytes {s : KernelState} {a n : Nat} {bytes : ByteArray}
    (read : memory s pid1 a n = some bytes) :
    bytes.size = n ∧ ∀ k, k < n → Control.gateByte s (a + k) = bytes.data[k]? := by
  cases ht : s.external.task? pid1 with
  | none => simp [memory, ht] at read
  | some task =>
    cases hs : s.external.space? task.space with
    | none => simp [memory, ht, hs] at read
    | some space =>
      generalize hl : (space.readPrefix s.external.backing .read a n).bytes = xs at read
      by_cases len : xs.length = n
      · have eq : octets xs = bytes := by
          simpa [memory, ht, hs, hl, len, guard, pure, bind, Option.bind] using read
        subst eq
        subst len
        have all := (Crypto.readPrefix_bytes xs a).mp hl
        refine ⟨by simp [octets, ByteArray.size], fun k hk => ?_⟩
        obtain ⟨user, byte⟩ := all ⟨k, hk⟩
        simp only [Control.gateByte, ht, hs, bind, Option.bind]
        change (if AddressSpace.isUserAddress (a + k) = true then _ else none) = _
        rw [if_pos user, byte]
        simp [octets]
      · simp [memory, ht, hs, hl, len, guard, pure, bind, Option.bind, failure, Alternative.failure] at read

/-- PID 1's memory can be read wherever every byte is there. -/
theorem memory_of_bytes {s : KernelState} {a n : Nat}
    (all : ∀ k, k < n → (Control.gateByte s (a + k)).isSome = true) (pos : 0 < n) :
    ∃ bytes, memory s pid1 a n = some bytes := by
  have first := all 0 pos
  cases ht : s.external.task? pid1 with
  | none => simp [Control.gateByte, ht, bind, Option.bind] at first
  | some task =>
    cases hs : s.external.space? task.space with
    | none => simp [Control.gateByte, ht, hs, bind, Option.bind] at first
    | some space =>
      have each : ∀ k, k < n → AddressSpace.isUserAddress (a + k) = true ∧
          ∃ b, space.readByte? s.external.backing .read (a + k) = some b := by
        intro k hk
        have one := all k hk
        simp only [Control.gateByte, ht, hs, bind, Option.bind] at one
        cases user : AddressSpace.isUserAddress (a + k) with
        | false => simp [user] at one
        | true =>
          rw [if_pos user] at one
          exact ⟨rfl, Option.isSome_iff_exists.mp one⟩
      let xs : List UInt8 := (List.range n).map fun k =>
        (space.readByte? s.external.backing .read (a + k)).getD 0
      have length : xs.length = n := by simp [xs]
      have whole : (space.readPrefix s.external.backing .read a xs.length).bytes = xs := by
        refine (Crypto.readPrefix_bytes xs a).mpr fun i => ?_
        have hi : i.val < n := length ▸ i.isLt
        obtain ⟨user, b, byte⟩ := each i.val hi
        refine ⟨user, ?_⟩
        simp [xs, byte]
      rw [length] at whole
      exact ⟨octets xs, by simp [memory, ht, hs, whole, length, guard, pure, bind, Option.bind]⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
