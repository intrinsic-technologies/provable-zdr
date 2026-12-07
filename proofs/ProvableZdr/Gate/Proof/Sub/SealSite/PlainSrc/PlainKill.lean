import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainPremises
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F400280
import ProvableZdr.Gate.Census.Rows.F400260
import ProvableZdr.Gate.Census.Rows.F4000c0
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P09
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400280
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400260
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4000c0
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitStatus
import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Proof.FaithfulPrefix
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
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
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Status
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
import ProvableZdr.Gate.Proof.Pid1Prov.IssueComplete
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
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkBytes
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainKill` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.Proof.Census ProvableZdr.Gate.Proof.WriteCensus
open ProvableZdr.Gate.Proof.Sub.Kept ProvableZdr.Gate.Proof.Launch ProvableZdr.Gate.CryptoBridge X86Proofs.Lift
open ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch (Active Outcome Silent CallStep Checks PostForkCalls KillRow WaitRow ReadRow SinkRead MarkerReadSite OutputReadSite KillTarget KillCheck kill_outcome wait_outcome wait_mismatch_outcome marker_read_outcome read_interrupted_outcome pending_outcome blocked_outcome)
open ProvableZdr.Gate.Proof.Sub.HandlerWalks (readSiteFacts killRow_of_site waitRow_of_site WaitStatusCopy ReadCopy ReadSiteFacts)
/-- The flags of a context. -/
abbrev fl (v : ThreadContext) : StatusFlags := StatusFlags.ofRFLAGS v.RFLAGS

/-- How far the walk is: before the `wait4` returned (`k0`); the status is at 0x447bb0 (`w1`), and
the record pointer stored (`w2`); the status in `ebp` (`w3`); the marker read returned (`m4`), and
the status stored (`m5`); off the path to 0x403902 (`off`). -/
inductive Lv where
  | k0 | w1 | w2 | w3 | m4 | m5 | off

/-- The bytes of each level. -/
def KMem (st : BitVec 32) (s : KernelState) : Lv → Prop
  | .w1 => Word s 0x447bb0 st
  | .w2 => Word s 0x447bb0 st ∧ Word s 0x447b98 (0x5510f1 : BitVec 64)
  | .w3 | .m4 => Word s 0x447b98 (0x5510f1 : BitVec 64)
  | .m5 => Word s 0x447b98 (0x5510f1 : BitVec 64) ∧ Word s 0x447ac4 st
  | _ => True

/-- The monitor's facts of each level: the session collects, and the active attempt has not
been collected (`k0`), has the status `st` and nothing read (`w*`), or the marker `mb` too. -/
def KMon (st : BitVec 32) (mb : ByteArray) (h : List Edge) : Lv → Prop
  | .k0 => ∃ keys j r t q, Coll h keys j r t q ∧ q.waited = none
  | .w1 | .w2 | .w3 => ∃ keys j r t q, Coll h keys j r t q ∧ q.waited = some ⟨st⟩ ∧
      q.marker = none ∧ q.output = ByteArray.empty
  | .m4 | .m5 => ∃ keys j r t q, Coll h keys j r t q ∧ q.waited = some ⟨st⟩ ∧
      q.marker = some mb ∧ q.output = ByteArray.empty
  | .off => True

/-- `rax` after an interrupted read. -/
abbrev eintr : BitVec 64 := 0xfffffffffffffffc

/-- PID 1's registers and flags at each instruction of `KillW`. -/
inductive KStage (st : BitVec 32) (mb : ByteArray) (pc : BitVec 64) (reg : Syntax.Reg → BitVec 64)
    (zf cf : Bool) : Lv → Prop where
  | killCall (ip : pc = 0x403860) : KStage st mb pc reg zf cf .k0
  | killWrap (ip : pc.toNat ∈ [0x400280, 0x400285, 0x400287, 0x40028a, 0x40028d, 0x400290, 0x400295,
      0x400297]) : KStage st mb pc reg zf cf .k0
  | afterKill (ip : pc.toNat ∈ [0x403865, 0x403868, 0x40386a, 0x40386e, 0x403874, 0x40387f,
      0x40388a]) : KStage st mb pc reg zf cf .k0
  | waitArg (ip : pc = 0x403892) (rsi : reg .rsi = 0x447bb0) : KStage st mb pc reg zf cf .k0
  | waitCall (ip : pc.toNat ∈ [0x403895, 0x400260, 0x400262, 0x400265, 0x400268, 0x40026b, 0x400270])
      (rsi : reg .rsi = 0x447bb0) (rdi : reg .rdi = reg .r13) : KStage st mb pc reg zf cf .k0
  | waited (ip : pc.toNat ∈ [0x400272, 0x40389a]) (same : reg .rax = reg .r13) :
      KStage st mb pc reg zf cf .w1
  | waitBad (ip : pc.toNat ∈ [0x400272, 0x40389a]) (other : reg .rax ≠ reg .r13) :
      KStage st mb pc reg zf cf .off
  | waitJne (ip : pc = 0x40389d) (z : zf = true) : KStage st mb pc reg zf cf .w1
  | waitJneBad (ip : pc = 0x40389d) (z : zf = false) : KStage st mb pc reg zf cf .off
  | spill (ip : pc = 0x4038a3) : KStage st mb pc reg zf cf .w1
  | load (ip : pc = 0x4038ab) : KStage st mb pc reg zf cf .w2
  | prep (ip : pc.toNat ∈ [0x4038b2, 0x4038b9, 0x4038bc, 0x4038c4])
      (ebp : (reg .rbp).setWidth 32 = st) : KStage st mb pc reg zf cf .w3
  | loop (ip : pc = 0x4038cc) (ebp : (reg .rbp).setWidth 32 = st) (r13 : reg .r13 = 0x447bb0) :
      KStage st mb pc reg zf cf .w3
  | loopDx (ip : pc.toNat ∈ [0x4038d1, 0x4038d4]) (ebp : (reg .rbp).setWidth 32 = st)
      (r13 : reg .r13 = 0x447bb0) (rdx : reg .rdx = 1) : KStage st mb pc reg zf cf .w3
  | readCall (ip : pc.toNat ∈ [0x4038d7, 0x4000c0, 0x4000c3, 0x4000c6, 0x4000c9, 0x4000ce])
      (ebp : (reg .rbp).setWidth 32 = st) (r13 : reg .r13 = 0x447bb0) (rdx : reg .rdx = 1)
      (rsi : reg .rsi = 0x447bb0) : KStage st mb pc reg zf cf .w3
  | intr (ip : pc.toNat ∈ [0x4000d0, 0x4038dc]) (ebp : (reg .rbp).setWidth 32 = st)
      (r13 : reg .r13 = 0x447bb0) (rax : reg .rax = eintr) : KStage st mb pc reg zf cf .w3
  | intrJe (ip : pc = 0x4038e0) (ebp : (reg .rbp).setWidth 32 = st) (r13 : reg .r13 = 0x447bb0)
      (z : zf = true) : KStage st mb pc reg zf cf .w3
  | marked (ip : pc.toNat ∈ [0x4000d0, 0x4038dc]) (ebp : (reg .rbp).setWidth 32 = st)
      (rax : (reg .rax).toNat = mb.size) (small : mb.size ≤ 1) : KStage st mb pc reg zf cf .m4
  | markedJe (ip : pc = 0x4038e0) (ebp : (reg .rbp).setWidth 32 = st)
      (rax : (reg .rax).toNat = mb.size) (small : mb.size ≤ 1) (z : zf = false) :
      KStage st mb pc reg zf cf .m4
  | markedCmp (ip : pc = 0x4038e2) (ebp : (reg .rbp).setWidth 32 = st)
      (rax : (reg .rax).toNat = mb.size) (small : mb.size ≤ 1) : KStage st mb pc reg zf cf .m4
  | markedJae (ip : pc = 0x4038e6) (ebp : (reg .rbp).setWidth 32 = st)
      (rax : (reg .rax).toNat = mb.size) (small : mb.size ≤ 1) (c : cf = true) :
      KStage st mb pc reg zf cf .m4
  | failed (ip : pc.toNat ∈ [0x4000d0, 0x4038dc]) (neg : (reg .rax).msb = true)
      (other : reg .rax ≠ eintr) : KStage st mb pc reg zf cf .off
  | failedJe (ip : pc = 0x4038e0) (neg : (reg .rax).msb = true) (z : zf = false) :
      KStage st mb pc reg zf cf .off
  | failedCmp (ip : pc = 0x4038e2) (neg : (reg .rax).msb = true) : KStage st mb pc reg zf cf .off
  | failedJae (ip : pc = 0x4038e6) (c : cf = false) : KStage st mb pc reg zf cf .off
  | status (ip : pc = 0x4038ec) (ebp : (reg .rbp).setWidth 32 = st)
      (rax : (reg .rax).toNat = mb.size) (small : mb.size ≤ 1) : KStage st mb pc reg zf cf .m4
  | tail (ip : pc.toNat ∈ [0x4038f3, 0x4038fb, 0x403900, 0x403902])
      (rax : (reg .rax).toNat = mb.size) (small : mb.size ≤ 1) : KStage st mb pc reg zf cf .m5
  | done (ip : pc = 0x40390a) : KStage st mb pc reg zf cf .off

theorem KMem.of_same {st : BitVec 32} {s u : KernelState} {j : Lv} (mem : KMem st s j)
    (same : ∀ a, 0x408000 ≤ a → a < 0x554728 → Control.gateByte u a = Control.gateByte s a) :
    KMem st u j := by
  have w : ∀ {a n : Nat} {v : BitVec n}, 0x408000 ≤ a → a + n / 8 ≤ 0x554728 → Word s a v →
      Word u a v := fun lo hi word => word.of_bytes fun k hk => same _ (by omega) (by omega)
  cases j with
  | w1 => exact w (by decide) (by decide) mem
  | w2 => exact ⟨w (by decide) (by decide) mem.1, w (by decide) (by decide) mem.2⟩
  | w3 => exact w (by decide) (by decide) mem
  | m4 => exact w (by decide) (by decide) mem
  | m5 => exact ⟨w (by decide) (by decide) mem.1, w (by decide) (by decide) mem.2⟩
  | k0 => trivial
  | off => trivial

/-- An edge that reports no call of PID 1 keeps the monitor's facts. -/
theorem KMon.peer {st : BitVec 32} {mb : ByteArray} {h : List Edge} {e : Edge} {j : Lv}
    (mon : KMon st mb h j) (peer : ∀ c, e.call = some c → c.tid ≠ pid1) : KMon st mb (h ++ [e]) j := by
  cases j with
  | k0 =>
    obtain ⟨keys, jj, r, t, q, coll, rest⟩ := mon
    exact ⟨keys, jj, r, t, q, coll.peer peer, rest⟩
  | w1 | w2 | w3 | m4 | m5 =>
    obtain ⟨keys, jj, r, t, q, coll, rest⟩ := mon
    exact ⟨keys, jj, r, t, q, coll.peer peer, rest⟩
  | off => trivial

/-- PID 1's step at an instruction that falls through. -/
theorem fall_at {pc n : BitVec 64} (spec : StepSpec pc (.ord .keep (.fall n))) {regs : List Syntax.Reg}
    (ok : regsOK (regRow regs) pc.toNat = true) {h : List Edge} {s : KernelState} {w : Cursor}
    {i : StepInputs} {u : KernelState} {es : List Event} (inv : InvSrc h s w)
    (sel : Control.selected s) (ip : s.RIP = pc) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = n ∧ ∀ r ∈ regs, u.regValue r = s.regValue r := by
  obtain ⟨row, _, next⟩ := spec inv.toInvariant sel ip run
  exact ⟨selected_of_run sel row, next.1, own_regs (r := regRow regs) ok inv.toInvariant sel (by rw [ip]) run⟩

/-- The bytes a store of `width` bytes at the constant `base` keeps. -/
theorem const_frame {pc base : BitVec 64} {width : Nat} (wr : WriteSpec pc (.const base width))
    (fits : base.toNat + width ≤ 2^64) {h : List Edge} {s : KernelState} {w : Cursor}
    {i : StepInputs} {u : KernelState} {es : List Event} (inv : InvSrc h s w)
    (sel : Control.selected s) (ip : s.RIP = pc) (run : Engine.step P s (.run i) = .next u es) :
    ∀ a, a < base.toNat ∨ base.toNat + width ≤ a → Control.gateByte u a = Control.gateByte s a := by
  intro a apart
  refine (wr inv.toInvariant sel ip run).1 a ?_
  rintro ⟨j, hj, rfl⟩
  have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + j < 2^64 by omega)]
  rw [e] at apart
  omega

theorem none_frame {pc : BitVec 64} (wr : WriteSpec pc .none) {h : List Edge} {s : KernelState}
    {w : Cursor} {i : StepInputs} {u : KernelState} {es : List Event} (inv : InvSrc h s w)
    (sel : Control.selected s) (ip : s.RIP = pc) (run : Engine.step P s (.run i) = .next u es) :
    ∀ a, Control.gateByte u a = Control.gateByte s a :=
  fun a => (wr inv.toInvariant sel ip run).1 a (fun x => x)

/-- A PC no span of the row holds. -/
def offRow (l : List Span) (n : Nat) : Bool := l.all fun p => !(decide (p.lo ≤ n) && decide (n ≤ p.hi))

theorem not_on {l : List Span} {n : Nat} (out : offRow l n = true) {h : List Edge} {v : ThreadContext}
    (ip : v.RIP.toNat = n) : ¬ ∃ p ∈ l, onSpan h v p := by
  rintro ⟨p, mem, lo, hi, _⟩
  have one := List.all_eq_true.mp out p mem
  change p.lo ≤ v.RIP.toNat at lo
  change v.RIP.toNat ≤ p.hi at hi
  rw [ip] at lo hi
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at one
  omega

theorem ip_of {pc : BitVec 64} {n : Nat} (e : pc.toNat = n) : pc = BitVec.ofNat 64 n := by
  rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The step's view: PID 1 selected after its step has only its captured context. -/
def KNext (st : BitVec 32) (mb : ByteArray) (j : Lv) (h : List Edge) (e : Edge) : Prop :=
  ∀ v, Here e.after v → (∃ p ∈ KillW.live ++ KillW.anchors, onSpan (h ++ [e]) v p) →
    ∃ st' mb' j', KStage st' mb' v.RIP v.get (fl v).ZF (fl v).CF j' ∧ KMem st' e.after j' ∧
      ∀ hh, KMon st mb hh j → KMon st' mb' hh j'

theorem KNext.sel {st : BitVec 32} {mb : ByteArray} {j : Lv} {h : List Edge} {e : Edge}
    (selU : Control.selected e.after)
    (k : (∃ p ∈ KillW.live ++ KillW.anchors, onSpan (h ++ [e]) (ThreadContext.capture e.after) p) →
      ∃ st' mb' j', KStage st' mb' e.after.RIP e.after.regValue (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF
        (StatusFlags.ofRFLAGS e.after.RFLAGS).CF j' ∧ KMem st' e.after j' ∧
        ∀ hh, KMon st mb hh j → KMon st' mb' hh j') : KNext st mb j h e := by
  intro v here on
  cases here_selected selU here
  exact k on

/-- Leaving the row: nothing to show. -/
theorem KNext.off {st : BitVec 32} {mb : ByteArray} {j : Lv} {h : List Edge} {e : Edge}
    (selU : Control.selected e.after) {n : Nat} (ip : e.after.RIP.toNat = n)
    (out : offRow (KillW.live ++ KillW.anchors) n = true) : KNext st mb j h e :=
  KNext.sel selU fun on => (not_on out ip on).elim

/-- The first instruction of the kill walk starts from the active, unwaited attempt. -/
theorem killW_start (phase : Launch.KillPhase) {h s u es i w w'}
    (inv : InvSrc h s w) (sel : Control.selected s) (ip : s.RIP = 0x40385d)
    (run : Engine.step P s (.run i) = .next u es)
    (next : InvSrc (h ++ [⟨s, .run i, u, es⟩]) u w') :
    ∀ v, Here u v →
      KStage 0 ByteArray.empty v.RIP v.get (fl v).ZF (fl v).CF .k0 ∧
      KMon 0 ByteArray.empty (h ++ [⟨s, .run i, u, es⟩]) .k0 := by
  obtain ⟨selected, pc, _⟩ := fall_at F4011a0P09.step40385d (regs := []) (by decide) inv sel ip run
  obtain ⟨keys, j, r, ph⟩ := phase next selected pc
  obtain ⟨t, q, _, active, attempt, eligible, _⟩ :=
    next.endpoint.refined.kill.call selected (by rw [pc]; decide)
  intro v here
  cases here_selected selected here
  exact ⟨.killCall pc, keys, j, r, t, q, ⟨ph, active, attempt⟩, eligible.2.1⟩

/-- Only the marked tail reaches the count store. -/
theorem KStage.at_count {st mb pc reg zf cf j} (stage : KStage st mb pc reg zf cf j)
    (atCount : pc = 0x403902) : j = .m5 ∧ (reg .rax).toNat = mb.size ∧ mb.size ≤ 1 := by
  subst pc
  cases stage <;> simp_all

/-- The store preceding the wait-status load spills the record address while preserving the status. -/
theorem killW_spill (source : ReachedSource) (bx : RowHolds Bx) (r15 : RowHolds R15)
    {h s u es i w w' st} (inv : InvSrc h s w) (sel : Control.selected s)
    (ip : s.RIP = 0x4038a3) (step : Engine.step P s (.run i) = .next u es)
    (next : InvSrc (h ++ [⟨s, .run i, u, es⟩]) u w') (mem : KMem st s .w1) :
    Control.selected u ∧ u.RIP = 0x4038ab ∧ KMem st u .w2 := by
  have ptr := r15_on source bx r15 inv sel
    ⟨⟨0x40376b, 0x4038a3, []⟩, by simp [R15], by change 0x40376b ≤ s.RIP.toNat; rw [ip]; decide,
      by change s.RIP.toNat ≤ 0x4038a3; rw [ip]; decide, List.nil_prefix⟩
  obtain ⟨selected, pc, _⟩ := fall_at F4011a0P10.step4038a3 (regs := []) (by decide) inv sel ip step
  obtain ⟨eff, _⟩ := F4011a0P10.row4038a3.step inv.endpoint.refined.machine sel ip step
  have stored : memLoad u.external (s.regValue .rsp + 0x1c8) 64 = s.regValue .r15 := eff.writes
  rw [phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide)), ptr] at stored
  have frame := const_frame W4011a0P10.write4038a3 (by decide) inv sel ip step
  exact ⟨selected, pc, Word.of_bytes mem (fun k _ => frame _ (.inr (by change 0x447b98 + 8 ≤ 0x447bb0 + k; omega))),
    Word.stored next.endpoint.refined.machine selected stored (by decide) (by decide)⟩

/-- Load the low 32 status bits before the marker read reuses its stack slot. -/
theorem killW_load {h s u es i w st} (inv : InvSrc h s w) (sel : Control.selected s)
    (ip : s.RIP = 0x4038ab) (step : Engine.step P s (.run i) = .next u es) (mem : KMem st s .w2) :
    Control.selected u ∧ u.RIP = 0x4038b2 ∧ (u.regValue .rbp).setWidth 32 = st ∧ KMem st u .w3 := by
  obtain ⟨eff, selected, _, same⟩ := reg_step F4011a0P10.row4038ab (d := .rbp) (fun _ => rfl)
    W4011a0P10.write4038ab inv sel ip step
  have value : u.regValue .rbp = (memLoad s.external (s.regValue .rsp + 0x1e0) 32).setWidth 64 := eff.writes
  rw [phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide))] at value
  have load := Word.load (a := 0x447bb0) inv.endpoint.refined.machine sel (by decide) mem.1 (by decide) (by decide)
  rw [show (0x4479d0 : BitVec 64) + 0x1e0 = 0x447bb0 by decide, load] at value
  exact ⟨selected, eff.rip, by rw [value, low32_zext], mem.2.of_bytes fun k _ => same _⟩

/-- Reconstruct the wait-status word from the very four bytes sampled by the monitor. -/
theorem word_of_wait_bytes {s : KernelState} {a : Nat} {bs : ByteArray}
    (read : memory s pid1 a 4 = some bs) : Word s a (BitVec.ofNat 32 (little bs)) := by
  obtain ⟨size, bytes⟩ := memory_bytes read
  obtain ⟨b0, b1, b2, b3, rfl⟩ := Pid1Entries.four_bytes bs size
  obtain ⟨w0, w1, w2, w3⟩ := Pid1Entries.stored_little b0 b1 b2 b3
  intro k hk
  change k < 4 at hk
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · rw [w0]; exact bytes 0 (by decide)
  · rw [w1]; exact bytes 1 (by decide)
  · rw [w2]; exact bytes 2 (by decide)
  · rw [w3]; exact bytes 3 (by decide)

/-- On a collected-child return the same status initializes the walk's memory and monitor. -/
theorem killW_wait {h e c t q keys j r tid bs n}
    (coll : Coll h keys j r t q) (unwaited : q.waited = none)
    (silent : Silent h e c t q) (nr : c.nr = 61) (result : c.result = some n)
    (child : q.child = some tid) (value : n = Int.ofNat tid.val)
    (who : c.args.arg1 = BitVec.ofNat 64 tid.val) (opts : c.args.arg3 = 0)
    (slot : c.args.arg2.toNat = 0x447bb0) (read : memory e.after pid1 c.args.arg2.toNat 4 = some bs) :
    ∃ st, KMem st e.after .w1 ∧ KMon st ByteArray.empty (h ++ [e]) .w1 := by
  have row := WaitRow.collected (a := monAt installed h) child value who opts read
  have outcome := wait_outcome silent nr result row
  rw [ite_eq_right (show ¬ n < 0 by rw [value]; exact Int.not_lt.mpr (Int.natCast_nonneg _))] at outcome
  have next := coll.kept outcome
  obtain ⟨mk, out⟩ := (unread_monAt h).all t q coll.active.2 unwaited
  rw [slot] at read
  exact ⟨_, word_of_wait_bytes read, keys, j, r, t, _, next, rfl, mk, out⟩

/-- Successful marker read, including a zero-length result on the status pipe. -/
theorem killW_marker {h e c t q keys j r id mb n st}
    (coll : Coll h keys j r t q) (waited : q.waited = some ⟨st⟩) (unmarked : q.marker = none)
    (empty : q.output = ByteArray.empty) (silent : Silent h e c t q) (nr : c.nr = 0)
    (result : c.result = some n) (read : SinkRead e c q n id mb) (pipe : q.pipes[2]? = some id)
    (small : mb.size ≤ 1) : KMon st mb (h ++ [e]) .m4 := by
  have outcome := marker_read_outcome silent nr result read pipe unmarked small
  exact ⟨keys, j, r, t, _, coll.kept outcome, waited, rfl, empty⟩

/-- The machine stores the marker count immediately before clearing the scratch buffer. -/
theorem killW_storeCount {h s u es i w w' st} (inv : InvSrc h s w)
    (sel : Control.selected s) (ip : s.RIP = 0x403902)
    (step : Engine.step P s (.run i) = .next u es)
    (next : InvSrc (h ++ [⟨s, .run i, u, es⟩]) u w') (mem : KMem st s .m5) :
    KMem st u .m5 ∧ Word u 0x447ba8 (s.regValue .rax) := by
  obtain ⟨selected, _, _⟩ := fall_at F4011a0P10.step403902 (regs := []) (by decide) inv sel ip step
  obtain ⟨eff, _⟩ := F4011a0P10.row403902.step inv.endpoint.refined.machine sel ip step
  have stored : memLoad u.external (s.regValue .rsp + 0x1d8) 64 = s.regValue .rax := eff.writes
  rw [phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide))] at stored
  have frame := const_frame W4011a0P10.write403902 (by decide) inv sel ip step
  refine ⟨⟨mem.1.of_bytes (fun k hk => frame _ (.inl ?_)), mem.2.of_bytes (fun k hk => frame _ (.inl ?_))⟩,
    Word.stored next.endpoint.refined.machine selected stored (by decide) (by decide)⟩
  · change k < 8 at hk; change 0x447b98 + k < 0x447ba8; omega
  · change k < 4 at hk; change 0x447ac4 + k < 0x447ba8; omega

/-- Carry the count, pointer, status, and collecting attempt through the scratch memset. -/
theorem mem2_after (source : ReachedSource) (holds : RowHolds Mem2)
    (atCount : ∀ {h s w}, InvSrc h s w → Control.selected s → s.RIP = 0x403902 →
      ∃ st mb, KMon st mb h .m5 ∧ KMem st s .m5 ∧ (s.regValue .rax).toNat = mb.size ∧ mb.size ≤ 1)
    {h s w} (inv : InvSrc h s w) (sel : Control.selected s) (ip : s.RIP = 0x403910) :
    ∃ st mb, ∃ c : BitVec 64, KMon st mb h .m5 ∧ KMem st s .m5 ∧ Word s 0x447ba8 c ∧
      c.toNat = mb.size ∧ mb.size ≤ 1 := by
  have since := holds inv _ (here_capture sel)
    ⟨Span.at 0x403910, by simp [Mem2], by change 0x403910 ≤ s.RIP.toNat; rw [ip]; decide,
      by change s.RIP.toNat ≤ 0x403910; rw [ip]; decide, List.nil_prefix⟩
  obtain ⟨pre, ⟨b, d, u, es⟩, w0, rest, i, split, inv0, run0, sel0, anchored, _, same, stay, _⟩ := since
  cases (show d = .run i from run0)
  obtain ⟨p, listed, lo, hi, _⟩ := anchored_plain (r := Mem2) rfl anchored
  have eq : p = Span.at 0x403902 := List.mem_singleton.mp listed
  subst p
  have pc : b.RIP = 0x403902 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  have step := reached_edge inv.reached (⟨b, .run i, u, es⟩ : Edge) (by rw [split]; simp)
  obtain ⟨_, ⟨_, next⟩⟩ := inv_around inv split
  obtain ⟨st, mb, mon, mem, count, small⟩ := atCount (InvSrc.mk inv0 (by src_at)) sel0 pc
  obtain ⟨saved, word⟩ := killW_storeCount (InvSrc.mk inv0 (by src_at)) sel0 pc step next mem
  refine ⟨st, mb, b.regValue .rax, ?_, ⟨saved.1.of_bytes ?_, saved.2.of_bytes ?_⟩, word.of_bytes ?_, count, small⟩
  · subst h
    refine carried_hist (J := fun hh _ => KMon st mb hh .m5) rest pre _ inv
      (mon.peer (by simp [Edge.call])) ?_
    intro a x z cut wa wb ia ib old
    apply old.peer
    intro c call parent
    obtain ⟨task, entry, found, ph, _⟩ := call_saved call parent
    exact free_of_stay source (l := Mem2.live ++ Mem2.anchors) (by decide +kernel)
      ia (stay a x z cut) task entry found (ph.imp_right Or.inl)
  · intro k hk; exact same _ ⟨(0x447b98, 0x447ba0), by decide, by omega, by change k < 8 at hk; omega⟩
  · intro k hk; exact same _ ⟨(0x447ac4, 0x447ac8), by decide, by omega, by change k < 4 at hk; omega⟩
  · intro k hk; exact same _ ⟨(0x447ba8, 0x447bb0), by decide, by omega, by change k < 8 at hk; omega⟩

/-- The accepted wait4 branch compares the kernel result to the saved PID argument.
The machine invariant supplies the child's PID bound and the readable status slot. -/
theorem killW_wait_return (waitSite : Launch.WaitSite) {h s w d u es c t q keys j r w'}
    (inv : InvSrc h s w) (next : InvSrc (h ++ [⟨s, d, u, es⟩]) u w')
    (site : siteAt h s = .launch) (coll : Coll h keys j r t q) (unwaited : q.waited = none)
    (silent : Silent h ⟨s, d, u, es⟩ c t q) (nr : c.nr = 61)
    (result : c.result = some c.args.arg1.toInt) (slot : c.args.arg2.toNat = 0x447bb0) :
    ∃ st, KMem st u .w1 ∧ KMon st ByteArray.empty (h ++ [⟨s, d, u, es⟩]) .w1 := by
  obtain ⟨_, _, saved, args, _⟩ := HandlerWalks.saved_of_call site silent.step.call silent.step.tid
  obtain ⟨_, _, tid, active, child, arg1, arg3⟩ := waitSite inv (nr ▸ saved)
  obtain ⟨_, rfl⟩ := HandlerWalks.Active.unique coll.active active
  have target : c.args.arg1 = BitVec.ofNat 64 tid.val := args ▸ arg1
  have limit : tid.val < 2^22 := ((inv.endpoint.refined.attempts.processes t _ coll.active.2).child tid child).2.1
  have signed : c.args.arg1.toInt = Int.ofNat tid.val := by
    rw [target, ← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    rfl
  obtain ⟨task, found, _⟩ := next.endpoint.pid1Process.task
  obtain ⟨bs, read⟩ := HandlerWalks.wait_status_memory (addr := c.args.arg2) next.endpoint.refined.machine.images
    found (by unfold HandlerWalks.StatusInBss; rw [slot]; decide)
  exact killW_wait coll unwaited silent nr result child signed target (args ▸ arg3) slot read

/-- The measured deadline kill cannot take the monitor's cleanup alternative in a collecting session. -/
theorem killW_killed {h e w c t q keys j r n}
    (inv : InvSrc h e.before w) (site : siteAt h e.before = .launch)
    (coll : Coll h keys j r t q) (silent : Silent h e c t q) (nr : c.nr = 62) (result : c.result = some n) :
    Coll (h ++ [e]) keys j r t {q with kill := some n} := by
  obtain ⟨other, found, ok⟩ := (Contracts.Attempt.monitor_inv installed (history h)).active t coll.active.1
  cases Option.some.inj (found.symm.trans coll.active.2)
  change Contracts.Attempt.PhaseOk (monAt installed h).session.phase _ at ok
  rw [coll.phase] at ok
  have calm := ok.2.2.2.1
  obtain ⟨_, row⟩ := killRow_of_site inv.toInvariant site silent.step nr n
  cases row with
  | deadline target quiet slept ph =>
    have outcome := kill_outcome silent nr result (.deadline target quiet slept ph)
    rw [quiet] at outcome
    exact coll.kept outcome
  | cleanup _ needed => simp [needed] at calm

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
