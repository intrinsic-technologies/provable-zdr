import ProvableZdr.Gate.Proof.Pid1Prov.ReadSavedOrigin
import ProvableZdr.Gate.Proof.Pid1Prov.IssueComplete
import ProvableZdr.Gate.Proof.Pid1Prov.OutputRead
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov
open ProvableZdr.Gate.Contracts.Reply

set_option maxRecDepth 4096

private theorem readRangeApart {a n : Nat} (first : 0x447ba0 ≤ a)
    (second : a+n ≤ 0x447fb0 ∨ 0x447fb8 ≤ a) :
    ∀ j < n, ¬ ReadReturnByte (a+j) := by
  intro j small
  unfold ReadReturnByte
  omega

private theorem phaseReadInputs {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (ip : s.RIP = 0x4000ce) {f : CallFrame}
    (head : (callStack h).head? = some f) (caller : f.edge.before.RIP.toNat ∈ phaseReadCallers) :
    let args := Engine.syscallArguments (ThreadContext.capture s)
    Engine.syscallNumber (ThreadContext.capture s) = 0 ∧
      args.arg2.toNat + args.arg3.toNat ≤ 2^64 ∧
      ∀ j < args.arg3.toNat, ¬ ReadReturnByte (args.arg2.toNat + j) := by
  obtain ⟨g, live, _, ptr, len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on ip
  have same : g = f := Option.some.inj (live.symm.trans head)
  subst g
  obtain ⟨_, _, before, source, active⟩ := atTopCaller inv src head
  let b := (0x4000ce, Wrappers.pre4000ce)
  obtain ⟨_, _, regs⟩ := callerAtIssue (b := b) (by decide +kernel) (by decide)
    inv src.extra.transfers src.prefixMachine on (by rw [ip]; rfl)
  have zero : s.regValue .rax = 0 := regs .rax
  refine ⟨?_, ?_⟩
  · change ((s.regValue .rax).setWidth 32).setWidth 64 = 0
    rw [zero]; rfl
  have phase : ∀ pc ∈ phaseReadCallers, 0x4011b1 ≤ pc ∧ pc ≤ 0x4057e4 := by decide
  have sp : f.edge.before.regValue .rsp = 0x4479d0 := by
    apply BitVec.toNat_inj.mp
    exact before.endpoint.refined.machine.dispatcher.stack _
      (Control.activeContext active.1 active.2) (.inl (phase _ caller))
  have visible := Control.activeContext active.1 active.2
  simp only [phaseReadCallers, List.mem_cons, List.not_mem_nil, or_false] at caller
  rcases caller with status | discard | output
  · have local_ := statusLocal before source visible (by change f.edge.before.RIP.toNat ∈ _; rw [status]; decide)
    rw [status] at ptr len
    change _ = f.edge.before.regValue .r13 at ptr
    change _ = 1 at len
    change f.edge.before.regValue .r13 = f.edge.before.regValue .rsp + 0x1e0 at local_
    rw [ptr, len, local_, sp]
    exact ⟨by decide, readRangeApart (by decide) (.inl (by decide))⟩
  · have local_ := discardLocal before source visible (by change f.edge.before.RIP.toNat ∈ _; rw [discard]; decide)
    rw [discard] at ptr len
    change _ = f.edge.before.regValue .r13 at ptr
    change _ = 1024 at len
    change f.edge.before.regValue .r13 = f.edge.before.regValue .rsp + 0x1e0 at local_
    rw [ptr, len, local_, sp]
    exact ⟨by decide, readRangeApart (by decide) (.inl (by decide))⟩
  · have bounds := outputReadExtent_of_spill outputSpill before source visible output
    rw [output] at ptr len
    change _ = f.edge.before.regValue .rbp at ptr
    change _ = f.edge.before.regValue .r13 at len
    rw [ptr, len]
    rcases bounds with ⟨p, n⟩ | ⟨lo, hi⟩
    · change f.edge.before.regValue .rbp = _ at p
      change f.edge.before.regValue .r13 = _ at n
      rw [p, n]
      exact ⟨by decide, readRangeApart (by decide) (.inl (by decide))⟩
    · change 0x5510fa ≤ (f.edge.before.regValue .rbp).toNat at lo
      change (f.edge.before.regValue .rbp).toNat + (f.edge.before.regValue .r13).toNat ≤ 0x554712 at hi
      exact ⟨Nat.le_trans hi (by decide), readRangeApart (by omega) (.inr (by omega))⟩

private theorem phaseReadDisjoint {h s w entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (saved : SavedEntry s entry) (ret : entry.returnPoint.rip = 0x4000d0)
    {f : CallFrame} (head : (callStack h).head? = some f)
    (caller : f.edge.before.RIP.toNat ∈ phaseReadCallers) :
    AvoidRel.SyscallWriteDisjoint ReadReturnByte s.external (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context) := by
  obtain ⟨pre, e, rest, v, cut, prior, active, ip, stack, operands, number⟩ :=
    readSavedOrigin inv src.prefixMachine saved ret
  obtain ⟨nr, bound, outside⟩ :=
    phaseReadInputs prior (Sub.Kept.src_prefix src cut) active ip (stack.symm ▸ head) caller
  rw [operands, number, nr]
  refine ⟨?_, outside⟩
  have used := Nat.min_le_left (Engine.syscallArguments (ThreadContext.capture e.before)).arg3.toNat
    LinuxUser.Syscalls.Files.maxRwCount
  omega

/-- Historical phase-read replies and retries miss both spill words. Archived
facts locate the original issue and give the buffer bounds before any copy. -/
theorem readReturnFrame_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : ReadReturnFrame h s := by
  apply readWrapperFrame_of_peer inv src.prefixMachine
  intro pre e tail f cut head caller notOwn returns a watched
  obtain ⟨v, archive⟩ := inv.prefix pre.length e (by simp [cut])
  have prior : Invariant installed pre e.before v := by simpa [cut] using archive
  have source := Sub.Kept.src_prefix src cut
  have data := source.extra.prefixData source.machine
  have step : Engine.step P e.before e.decision = .next e.after e.events :=
    reached_edge_step inv.reached (show e ∈ h by rw [cut]; simp)
  have frame : AvoidRel ReadReturnByte e.before.external e.after.external ∧ NoKvmDevice e.after.external :=
    avoidRel_nonPid1Run (Q := ReadReturnByte) (s := e.before) (u := e.after)
    data source.extra.noKvmDevice source.machine notOwn
    (fun _ call _ _ _ => ?_) (fun _ task entry wait _ found blocked => ?_)
    step
  · have range : Pid1BssAddress a := by
      rcases watched with left | right <;> omega
    change gateByteData e.after.external a = gateByteData e.before.external a
    exact frame.1.bytes data a range watched
  · obtain ⟨_, found, pending⟩ := pendingSyscall_lookup call
    exact phaseReadDisjoint prior source ⟨_, found, .inl pending⟩
      (returns _ _ found (.inl pending)) head caller
  · exact (source.extra.stop.pid1WaitArgs found blocked).writeDisjoint
      (phaseReadDisjoint prior source ⟨_, found, .inr ⟨wait, blocked⟩⟩
        (returns _ _ found (.inr (.inl ⟨wait, blocked⟩))) head caller)

end ProvableZdr.Gate.Proof.Pid1Prov
