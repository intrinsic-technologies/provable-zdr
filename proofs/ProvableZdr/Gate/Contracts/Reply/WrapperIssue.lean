import ProvableZdr.Gate.Proof.FaithfulPrefix
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentFrames
import ProvableZdr.Gate.Contracts.Coverage.MachineFields
import ProvableZdr.Gate.Contracts.Coverage.StackOwn
import ProvableZdr.Gate.Contracts.CallSetup.WrapperEntryPush
import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssueFrame
import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssueRoutes
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Reply.WritePeerFrame
import ProvableZdr.Gate.Contracts.Reply.StreamWrite
import ProvableZdr.Gate.Contracts.Reply.MeasuredWrite
import ProvableZdr.Gate.Contracts.CallSetup.VisiblePeer
import ProvableZdr.Gate.Contracts.CallSetup.VisibleChild
import ProvableZdr.Gate.Contracts.CallSetup.ContinuationCut

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs.Bridge X86 X86Proofs
open Proof.CallSetup

/-- The five session writers and the four other callers of the measured
write wrapper exhaust its direct CALLs. The alternatives are the heartbeat,
model weights, child stdin and the child status reporter. -/
theorem write_call_sites {pc : Nat} (call : gateCallLength pc = some 5)
    (target : relativeBranchAt pc = some 0x400160) :
    pc ∈ ReleasePC.frameWrites ∨ pc ∈ [0x40057f,0x4031e9,0x403379,0x405dcd] := by
  have checked : measuredCallPCs.all (fun p =>
      relativeBranchAt p != some 0x400160 || (ReleasePC.frameWrites ++ [0x40057f,0x4031e9,0x403379,0x405dcd]).contains p) = true := by
    decide +kernel
  have row := List.all_eq_true.mp checked pc (measured_call_in_table call)
  simpa [target, or_assoc] using row

/-- Each listed write caller decodes to this same five-byte direct CALL. -/
theorem write_call_sites_iff (pc : Nat) :
    gateCallLength pc = some 5 ∧ relativeBranchAt pc = some 0x400160 ↔
      pc ∈ ReleasePC.frameWrites ∨ pc ∈ [0x40057f,0x4031e9,0x403379,0x405dcd] := by
  refine ⟨fun h => write_call_sites h.1 h.2, ?_⟩
  intro listed
  have measured : (ReleasePC.frameWrites ++ [0x40057f,0x4031e9,0x403379,0x405dcd]).all (fun p =>
      gateCallLength p == some 5 && relativeBranchAt p == some 0x400160) = true := by decide +kernel
  simpa using List.all_eq_true.mp measured pc (List.mem_append.mpr listed)

end ProvableZdr.Gate.Contracts.Reply

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup X86Proofs X86

/-- Coverage of reached transfers into the measured gate text. -/
theorem GateContract.gateTransferCoverage : GateTransferCoverage :=
  Coverage.gateTransferCoverage_local

theorem GateContract.savedEntryIssue : SavedEntryIssue :=
  savedEntryIssue_of_machine reached_machineInv

/-- Reached machine invariants supply both descriptor targets and the saved wait class. -/
theorem GateContract.positiveStreamWrite_of_reachedMachineInv (rmi : Receive.ReachedMachineInv) :
    PositiveStreamWrite :=
  positiveStreamWrite_of_machine rmi (fun mi call => ChildCases.callerTargets mi call)
    (fun inv mi found phase => ChildCases.reachedWaits inv mi _ _ _ _ found phase)

theorem GateContract.positiveStreamWrite : PositiveStreamWrite :=
  GateContract.positiveStreamWrite_of_reachedMachineInv reached_machineInv

theorem GateContract.childStepParentFrame : ChildStepParentFrame := by
  intro h w e ctx inv step child visible quiet
  have frame := fun f => Proof.childStepParentFrame f inv (reached_machineInv inv) step child visible quiet
  exact ⟨(frame ⟨e,0⟩).1, fun f _ => (frame f).2⟩

open MachineInv in
/-- The machine invariant at every invariant state. -/
theorem GateContract.machineInv {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) : MachineInv s :=
  inv.inductSource boot machineInv_step

set_option maxRecDepth 8192 in
/-- A recorded PID-1 instruction that arrives at the write wrapper's entry is
a five-byte direct CALL. The instruction before the entry in the text is the
RET at 0x400157, which does not fall through. -/
theorem GateContract.write_wrapper_entry_instruction (coverage : GateTransferCoverage) {h w} {e : Edge} {pc}
    (inv : Invariant installed h e.before w) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (arrived : parentAt e.after writePrelude.entry) (record : parentInstruction e = some pc) :
    gateCallLength e.before.RIP.toNat = some 5 := by
  have lo : 0x400000 < writePrelude.entry.toNat := by decide
  have hi : writePrelude.entry.toNat < 0x407000 := by decide
  obtain ⟨i,run,sel,ip⟩ := parentInstruction_source record
  cases e with
  | mk s d u es =>
    change d = .run i at run
    subst d
    by_cases live : Control.LiveCrypto h s
    · rcases live_gate_arrival live step arrived (Nat.le_of_lt lo) hi with same | ⟨_,_,_,_,_,call⟩
      · rw [same.1] at record
        contradiction
      · have crypto : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ writePrelude.entry.toNat := by decide +kernel
        exact (crypto _ call.call rfl).elim
    have transfer := coverage inv step live (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) lo hi arrived
    cases transfer with
    | idle quiet _ =>
      rw [quiet] at record
      contradiction
    | next src ran _ adjacent falls =>
      have prev : previousStart writePrelude.entry.toNat = some 0x400157 := by decide +kernel
      have at157 : src.toNat = 0x400157 := (Option.some.inj (adjacent.symm.trans prev))
      rw [at157] at falls
      exact (falls (by decide +kernel)).elim
    | direct low high branch =>
      have listed := relative_source_listed low high (Nat.le_of_lt lo) hi branch
      have calls : ∀ p ∈ gateDirectSources writePrelude.entry.toNat, gateCallLength p = some 5 := by decide +kernel
      exact calls _ listed
    | repeated site =>
      exact ((by decide +kernel : writePrelude.entry.toNat ∉ ReleasePC.repeatString) site).elim
    | indirect site =>
      exact ((by decide +kernel : writePrelude.entry.toNat ∉ indirectTargets) site).elim
    | continuation word =>
      exact Bool.noConfusion (word.symm.trans (by decide +kernel : savedContinuation writePrelude.entry.toNat = false))

private theorem recorded_write_call {h w} {e : Edge}
    (coverage : GateTransferCoverage) (inv : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (arrived : parentAt e.after writePrelude.entry) (recorded : parentInstruction e ≠ none) :
    parentInstruction e = some e.before.RIP ∧ gateCallLength e.before.RIP.toNat = some 5 := by
  obtain ⟨pc,record⟩ := Option.ne_none_iff_exists'.mp recorded
  obtain ⟨i,run,sel,ip⟩ := parentInstruction_source record
  exact ⟨by rw [record,ip], GateContract.write_wrapper_entry_instruction coverage inv step arrived record⟩

/-- The transition entering the write wrapper is a recorded five-byte direct CALL. -/
theorem GateContract.write_wrapper_entry_recorded {h w} {e : Edge}
    (inv : Invariant installed h e.before w) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (arrived : parentAt e.after writePrelude.entry)
    (changed : ¬ (parentInstruction e = none ∧ parentAt e.before writePrelude.entry)) :
    parentInstruction e = some e.before.RIP ∧ gateCallLength e.before.RIP.toNat = some 5 := by
  apply recorded_write_call GateContract.gateTransferCoverage inv step arrived
  intro quiet
  exact changed ⟨quiet, parentAt_of_peer inv (reached_machineInv inv) step quiet arrived (by decide +kernel)⟩

/-- Along the write prologue the frame of every live caller suffices at a peer decision. -/
theorem GateContract.write_wrapper_peers_of (child : ChildStepParentFrame) {pre w} {issue : Edge}
    (source : Invariant installed pre issue.before w) : ConcurrentWrapperPeers writePrelude pre := by
  refine @Contracts.Reply.write_peers_of_frame ?_ pre w issue source
  intro h w e ctx pre s v i u _ _ _ _ inv step outstanding shown member quiet
  have frame := child inv step outstanding shown quiet
  exact ⟨frame.1,frame.2 _ member⟩

/-- Concurrent decisions preserve the parent's saved context and CALL slot along
the original write prologue. The provider covers the child-free case. -/
theorem GateContract.write_wrapper_peers {pre w} {issue : Edge}
    (source : Invariant installed pre issue.before w)
    (step : Engine.step P issue.before issue.decision = .next issue.after issue.events)
    (recognized : parentInstruction issue = some writePrelude.issue) :
    ConcurrentWrapperPeers writePrelude pre :=
  GateContract.write_wrapper_peers_of GateContract.childStepParentFrame source

private theorem saved_of_use {e : Edge} {entry} (use : Contracts.Reply.UsesWriteEntry e entry) :
    Contracts.Reply.SavedEntry e.before entry := by
  cases use with
  | reply selected d call pending same =>
    have present : e.before.external.task? pid1 = some call.task := Option.get_mem call.present
    have observed : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
    refine ⟨call.task,present,?_⟩
    subst same
    cases ph : call.task.phase <;> simp_all [Task.Phase.syscallEntry?]
  | resume d t lookup blocked => exact ⟨t,lookup,.inr ⟨_,blocked⟩⟩

/-- The saved entry a packet uses is a write issued by a recorded PID-1
instruction two bytes before its return point: that instruction is the
measured write SYSCALL. The PID-1 context field of the machine invariant at
the packet supplies the measured return point. -/
theorem GateContract.packet_write_issue_of_recorded {edge issue : Edge} {entry : SyscallEntry} {pc : BitVec 64}
    (mi : MachineInv edge.before) (saved : Contracts.Reply.UsesWriteEntry edge entry)
    (number : (Engine.syscallNumber entry.context).toNat = 1)
    (recorded : parentInstruction issue = some pc) (returns : entry.returnPoint.rip = pc + 2) :
    parentInstruction issue = some writePrelude.issue := by
  have ret := Contracts.Reply.measured_write_return mi.pid1Ctx (saved_of_use saved) number
  have same : pc = (0x40016e : BitVec 64) := by
    have next := returns.symm.trans ret
    have sub := congrArg (fun x : BitVec 64 => x - 2) next
    simpa [BitVec.add_sub_cancel] using sub
  rw [recorded,same]
  rfl

/-- The edge introducing the saved entry of a positive session packet is
PID 1's write SYSCALL. This applies at issuance and on credit retries. -/
theorem GateContract.packet_write_issue {h pre delay : List Edge} {edge issue : Edge} {c : Call} {w : Cursor}
    {id : Nat} {payload : ByteArray} {entry : SyscallEntry}
    (inv : Invariant installed h edge.before w) (step : Engine.step P edge.before edge.decision = .next edge.after edge.events)
    (call : edge.call = some c) (who : c.tid = pid1)
    (stream : SocketOp.stream id payload ∈ edge.events.filterMap installed.vsock.output) (positive : payload ≠ .empty)
    (session : ∃ ops suffix, edge.events.filterMap installed.vsock.output = ops ++ .stream id payload :: suffix ∧
      (channels (vsockOut installed.vsock (history h) ++ ops.map (edge.actor,·))).active.lookup id = some 5000)
    (interval : Contracts.Reply.EntryInterval h entry pre issue delay) (saved : Contracts.Reply.UsesWriteEntry edge entry) :
    parentInstruction issue = some writePrelude.issue := by
  obtain ⟨pc,recorded,returns⟩ := GateContract.savedEntryIssue inv interval
  have number := GateContract.positiveStreamWrite inv step call who stream positive saved
  exact GateContract.packet_write_issue_of_recorded (GateContract.machineInv inv)
    saved number recorded returns

end ProvableZdr.Gate.Proof
