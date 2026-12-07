import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameBoundaryRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameTrace
import ProvableZdr.Gate.Contracts.Wire.ReadFrameProtocol
import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite
import ProvableZdr.Gate.Contracts.Reply.ObserveShape
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor

namespace ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary
open Spec Spec.Gate LinuxUser CallSetup Contracts.Wire
open Contracts.Attempt (advance_def emit_def pause_def noChild_def sealBeforeSleep_def sendFrame_def)
open Contracts.Reply (wireOf wiresOf rxc)

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch

/-- A tight read leaves nothing buffered even if the parser rejects the header. -/
theorem pending_of_full {s : Session} {bs : ByteArray} (recv : Receiving s.phase)
    (full : (s.pending ++ bs).size = 8 + Hpke.fromBE ((s.pending ++ bs).extract 4 8)) :
    (step s (.wire bs)).pending = .empty := by
  cases read_parse recv bs (Nat.le_of_eq full) with
  | buffer short _ => rcases short with small | small <;> omega
  | reject _ _ _ empty => exact empty
  | dispatch _ _ _ _ run =>
    rw [run]
    exact (privconst% ProvableZdr.Gate.Contracts.Wire.ReadFrameProtocol
      ProvableZdr.Gate.Contracts.Wire.dispatch_empty) recv _

theorem pending_of_fed {h0 h : List Edge} {bs : ByteArray}
    (recv : Receiving (monAt installed h0).session.phase) (fed : Fed h0 h bs)
    (full : bs.size = 8 + lenOf bs) : (monAt installed h).session.pending = .empty := by
  rw [show (monAt installed h).session = _ from fed.1]
  apply pending_of_full (s := {(monAt installed h0).session with pending := .empty}) recv
  simpa [lenOf] using full

/-- Both machine exits consume exactly the bytes buffered by the monitor. -/
theorem pending_of_complete {h0 h : List Edge} {ctx : Ctx}
    (recv : Receiving (monAt installed h0).session.phase) (input : CompleteRead h0 h ctx) :
    (monAt installed h).session.pending = .empty := by
  obtain ⟨t, data, _, fits, fed, _, _⟩ := input.encoded
  exact pending_of_fed recv fed (by
    rw [lenOf, encoded_size, (encoded_fields (Frame.mk t data) fits).2.2.1])

/-- All monitor actions other than receiving bytes preserve an empty input buffer. -/
theorem step_empty {s : Session} {input : Input} (empty : s.pending = .empty)
    (noWire : wireOf input = .empty) : (step s input).pending = .empty := by
  have advanced : (Advance s input).pending = .empty := by
    rw [advance_def]
    split <;> (try simp only [noChild_def, sealBeforeSleep_def, sendFrame_def, emit_def, pause_def,
      Receive.rejectLoad_def]) <;> (repeat' split) <;>
      first | rfl | exact empty | simpa [wireOf, empty] using noWire
  unfold step
  rw [Receive.drain_short _ (by rw [advanced]; decide)]
  exact advanced

theorem inputs_empty {s : Session} {ins : List Input} (empty : s.pending = .empty)
    (noWire : wiresOf ins = .empty) : (ins.foldl step s).pending = .empty := by
  induction ins generalizing s with
  | nil => exact empty
  | cons i ins ih =>
    have size := congrArg ByteArray.size noWire
    change (wireOf i ++ wiresOf ins).size = 0 at size
    rw [ByteArray.size_append] at size
    have zero {b : ByteArray} (h : b.size = 0) : b = .empty :=
      ByteArray.ext (Array.eq_empty_of_size_eq_zero h)
    exact ih (step_empty empty (zero (by omega))) (zero (by omega))

theorem pending_snoc {h : List Edge} {e : Edge} (empty : (monAt installed h).session.pending = .empty)
    (noWire : (rxc installed e).getD .empty = .empty) :
    (monAt installed (h ++ [e])).session.pending = .empty := by
  obtain ⟨ins, session, _, wire, _⟩ := Contracts.Reply.observe_shape (monAt installed h) e
  change (monitor installed (history (h ++ [e]))).session.pending = .empty
  simp only [monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (observe installed (monAt installed h) e).session.pending = .empty
  rw [session]
  exact inputs_empty empty (wire.trans noWire)

theorem pending_append {h rest : List Edge} (empty : (monAt installed h).session.pending = .empty)
    (noWire : ∀ e ∈ rest, (rxc installed e).getD .empty = .empty) :
    (monAt installed (h ++ rest)).session.pending = .empty := by
  induction rest generalizing h with
  | nil => simpa using empty
  | cons e rest ih =>
    rw [← List.singleton_append, ← List.append_assoc]
    exact ih (pending_snoc empty (noWire e List.mem_cons_self)) (fun x m => noWire x (.tail _ m))

open Sub.Kept

/-- The three read-wrapper calls in the record arms copy pipe data. This is the
descriptor fact needed from the launch path, including the held file on resume. -/
def ArmReadFileAt (pre : List Edge) (e : Edge) : Prop :=
  ∀ {w : Cursor} {c : Call} {f : OpenFile},
    Invariant installed pre e.before w → Parts pre e.before →
    (∀ {prev x tail}, pre = prev ++ x :: tail → Parts prev x.before) →
    e.call = some c → c.tid = pid1 → c.nr = 0 → e.callFile c = some f →
    (∃ caller ∈ [0x4038d7, 0x403954, 0x405781], [caller] <+: callSites pre) →
    installed.vsock.peer e.before f ≠ some (3,5000)

/-- The descriptor facts for the arm reads that actually occur in `h`. -/
def ArmReadFilesOn (h : List Edge) : Prop :=
  ∀ {pre e tail}, h = pre ++ e :: tail → ArmReadFileAt pre e

private theorem read_pc : ∀ row ∈ Coverage.syscallRows, row.2 = 0 → row.1 = 0x4000ce := by decide
private theorem arm_read_chains : ∀ p ∈ afterRead.live ++ afterRead.anchors,
    p.lo ≤ 0x4000ce → 0x4000ce ≤ p.hi →
    ∃ caller ∈ [0x4038d7, 0x403954, 0x405781], p.chain = [caller] := by decide

/-- Every wire byte after the frame exit is excluded by the row's three pipe callers. -/
private theorem boundary_of_done_on {h s w} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x401146) (files : ArmReadFilesOn h)
    (done : ∀ {pre x tail}, h = pre ++ x :: tail → Control.selected x.before →
      x.before.RIP.toNat = 0x400d10 → (monAt installed pre).session.pending = .empty) :
    (monAt installed h).session.pending = .empty := by
  have on : ∃ p ∈ afterRead.live, onSpan h (Machine.ThreadContext.capture s) p := by
    refine ⟨⟨0x400e7a, 0x401146, []⟩, by decide, ?_⟩
    change 0x400e7a ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x401146 ∧ [] <+: callSites h
    rw [pc]
    exact ⟨by decide, by decide, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest, i, split, _, run, active, anchor, _, _, stay, _⟩ :=
    afterRead_holds inv parts (fun split => past split) _ (.inl (Control.activeContext sel.1 sel.2)) on
  have start : e0.before.RIP.toNat = 0x400d10 := by
    rcases anchor with ⟨_, p, pm, lo, hi, _⟩ | ⟨p, pm, _⟩
    · obtain rfl := List.mem_singleton.mp pm
      exact Nat.le_antisymm hi lo
    · cases pm
  have empty := done split active start
  have first : (rxc installed e0).getD .empty = .empty := by
    have nc : e0.call = none := by simp [Edge.call, run]
    simp [rxc, nc]
  rw [split, ← List.singleton_append, ← List.append_assoc]
  apply pending_append (pending_snoc empty first)
  intro x member
  obtain ⟨pre, post, restEq⟩ := List.append_of_mem member
  have decomp : h = (h0 ++ e0 :: pre) ++ x :: post := by simp [split, restEq]
  obtain ⟨_, source⟩ := Receive.inv_step_source inv decomp
  have m := past decomp
  apply Contracts.Reply.rxc_empty_of
  intro c call pid nr f file peer bs _
  obtain ⟨_, entry, a, _, _, _, measured, here, atPc⟩ := Sub.SealSite.call_site_of_machine m.machine call pid
  have aPc := read_pc _ measured nr
  have ip := (congrArg BitVec.toNat atPc).trans aPc
  obtain ⟨p, pm, lo, hi, chain⟩ := stay pre x post restEq _ here
    (by rw [ip]; decide +kernel)
  rw [ip] at lo hi
  obtain ⟨caller, member, eq⟩ := arm_read_chains p pm lo hi
  have earlier : ∀ {prev y tail}, h0 ++ e0 :: pre = prev ++ y :: tail → Parts prev y.before := by
    intro prev y tail cut
    apply past (pre := prev) (x := y) (tail := tail ++ x :: post)
    rw [decomp, cut]
    simp
  exact (files decomp source m earlier call pid nr file ⟨caller, member, eq ▸ chain⟩ peer).elim

/-- At the first instruction after the two read loops, every kind has either delivered
a full body or finished with an eight-byte header announcing length zero. -/
theorem pending_at_done {h s w} (inv : Invariant installed h s w) (past : Earlier h)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400d10) :
    (monAt installed h).session.pending = .empty := by
  have vis := (trace inv past).visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat h s (Machine.ThreadContext.capture s) at vis
  rw [pc] at vis
  change ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧ DoneRead h0 h s (Machine.ThreadContext.capture s) at vis
  obtain ⟨_, _, _, trail, done⟩ := vis
  exact pending_of_complete trail.since.receiving done.input

/-- The kernel copies after the frame exit on the three arm read calls use non-session
files. The source data and the earlier source data suffice for the rest of the boundary. -/
theorem frameBoundary_of_prefixFiles {h s w} (files : ArmReadFilesOn h) (inv : Invariant installed h s w)
    (parts : Parts h s) (past : Earlier h) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x401146) : (monAt installed h).session.pending = .empty := by
  apply boundary_of_done_on inv parts (fun split => (past split).1) sel pc files
  intro pre x tail split active atDone
  obtain ⟨_, before⟩ := Receive.inv_step_source inv split
  apply pending_at_done before _ active atDone
  intro prev y rest cut
  exact past (pre := prev) (x := y) (tail := rest ++ x :: tail) (by rw [split, cut]; simp)

end ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary
