import ProvableZdr.Gate.Proof.Machine.ChildRead
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls
import ProvableZdr.Gate.Proof.EngineSafety
import ProvableZdr.Gate.Proof.Engine
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A reply observed in the joint kernel reads the same syscall number and arguments in the
paired isolated kernel. The two reply results may differ. -/
private theorem matchingReply {joint solo : Edge} {c : Call} {ans}
    (observed : joint.call = some c) (jointReply : joint.decision = .reply ans)
    (soloReply : solo.decision = .reply ans) (current : solo.before.external.current = some c.tid)
    (paired : KernelEntry c.tid joint solo) :
    ∃ soloCall, solo.call = some soloCall ∧ soloCall.tid = c.tid ∧
      soloCall.nr = c.nr ∧ soloCall.args = c.args := by
  obtain ⟨ref, _, nr, args, _⟩ := Contracts.Attempt.call_reply jointReply observed
  obtain ⟨selected, found, phase⟩ := pendingSyscall_lookup ref
  change (match (joint.before.external.task? c.tid).map Task.phase,
      (solo.before.external.task? c.tid).map Task.phase with
    | some (.syscall x), some (.syscall y) | some (.blocked x _), some (.blocked y _) => x = y
    | some (.exiting x), some (.exiting y) => x = y
    | some (.trapped x), some (.trapped y) => x = y
    | _, _ => _) at paired
  simp only [found, Option.map_some, phase] at paired
  cases hit : solo.before.external.task? c.tid with
  | none => simp [hit, current] at paired
  | some t =>
    cases ph : t.phase <;> simp [hit, ph, current] at paired
    rename_i e
    obtain ⟨q, pending, _, entry⟩ := pendingSyscall?_of current hit ph
    simp [Edge.call, soloReply, current, pending, entry, ← paired, nr, args]

/-- Apply the engine read premise at an exhausted isolated prefix and transfer the lookup for
the selected descriptor back to the joint reply. -/
theorem readReply_of_prefix {s u loaded : KernelState} {ans es c l lim body sys user ports}
    (mi : MachineInv s) (observed : (Edge.mk s (.reply ans) u es).call = some c)
    (child : c.tid ≠ pid1) (engine : childExecutable s c.tid = some 4)
    (read : c.nr = 0 ∨ c.nr = 19)
    (launch : Llama2c.LaunchFor engineElf loaded c.tid l lim body sys user ports)
    (ds : List Decision) (live : (Ladder.trace P loaded ds).ending = .exhausted)
    {v events} (accepted : Engine.step P (Ladder.trace P loaded ds).state (.reply ans) = .next v events)
    (paired : KernelEntry c.tid ⟨s, .reply ans, u, es⟩ ⟨(Ladder.trace P loaded ds).state, .reply ans, v, events⟩)
    (current : (Ladder.trace P loaded ds).state.external.current = some c.tid)
    (transfer : (descriptorFile? (Ladder.trace P loaded ds).state c.tid (c.args.arg1.setWidth 32).toNat).isSome = true →
      (descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat).isSome = true) :
    ∃ f, (Edge.mk s (.reply ans) u es).callFile c = some f ∧
      ChildEngineFile (c.args.arg1.setWidth 32).toNat f := by
  obtain ⟨other, seen, sameTid, nr, args⟩ := matchingReply observed rfl rfl current paired
  have present := Engine.prefixReadDescriptorPresent launch ds live accepted seen sameTid (nr ▸ read)
  rw [args] at present
  exact readReply mi child engine (Option.isSome_iff_exists.mp (transfer (Option.isSome_iff_exists.mpr present)))

/-- The reached engine projection supplies an isolated prefix for this particular joint reply.
Only its selected descriptor, saved entry and next successful decision enter the read proof. -/
def JointReadReplyAt (s : KernelState) (ans : List Syscalls.Answer) (u : KernelState)
    (es : List Event) (c : Call) : Prop :=
    Engine.step P s (.reply ans) = .next u es → (Edge.mk s (.reply ans) u es).call = some c →
    c.tid ≠ pid1 → childExecutable s c.tid = some 4 → (c.nr = 0 ∨ c.nr = 19) →
    ∃ loaded l lim body sys user ports, Llama2c.LaunchFor engineElf loaded c.tid l lim body sys user ports ∧
      ∃ ds, let tr := Ladder.trace P loaded ds
        tr.ending = .exhausted ∧ tr.state.external.current = some c.tid ∧ ∃ v events,
        Engine.step P tr.state (.reply ans) = .next v events ∧
        KernelEntry c.tid ⟨s, .reply ans, u, es⟩ ⟨tr.state, .reply ans, v, events⟩ ∧
        ((descriptorFile? tr.state c.tid (c.args.arg1.setWidth 32).toNat).isSome = true →
          (descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat).isSome = true)

theorem jointReadReplyAt_of_replay {h s ans u es c} (replay : Extra.EngineReplay h s) :
    JointReadReplyAt s ans u es c := by
  intro step seen child engine _
  obtain ⟨ref,_,_,_,_⟩ := Contracts.Attempt.call_reply
    (show (Edge.mk s (.reply ans) u es).decision = .reply ans from rfl) seen
  obtain ⟨loaded,l,lim,body,sys,user,ports,launch,ds,live,cur,v,events,accepted,entry,present⟩ :=
    replay.readPrefix child engine ref step
  exact ⟨loaded,l,lim,body,sys,user,ports,launch,ds,live,cur,v,events,accepted,entry,present _⟩

/-- The read witness of the syscall policy at an observed engine reply, including errno returns. -/
theorem readReplyAt_of_replay {h s ans u es c} (replay : Extra.EngineReplay h s) (mi : MachineInv s)
    (step : Engine.step P s (.reply ans) = .next u es) (seen : (Edge.mk s (.reply ans) u es).call = some c)
    (child : c.tid ≠ pid1) (engine : childExecutable s c.tid = some 4) (read : c.nr = 0 ∨ c.nr = 19) :
    ∃ f, (Edge.mk s (.reply ans) u es).callFile c = some f ∧
      ChildEngineFile (c.args.arg1.setWidth 32).toNat f := by
  obtain ⟨_, _, _, _, _, _, _, launch, ds, live, current, _, _, accepted, paired, transfer⟩ :=
    jointReadReplyAt_of_replay replay step seen child engine read
  exact readReply_of_prefix mi seen child engine read launch ds live accepted paired current transfer

end ProvableZdr.Gate.Proof.ChildFds

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser

/-- The engine's saved read entry and the pipe wait installed by that call retain the same
open-file identity. The blocked-call history supplies this source-state fact. -/
theorem blockedReadPipe_of_invariant {h s w} (_inv : Invariant installed h s w)
    (mi : MachineInv s) : BlockedReadPipe s :=
  mi.childFds.readWaits

end ProvableZdr.Gate.Proof.ChildFds

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser

/-- The read field of `FilesAt` for every observed engine call. -/
theorem filesAtRead_of_replay {h s w d u es c} (inv : Invariant installed h s w)
    (replay : Extra.EngineReplay h s) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (observed : (Edge.mk s d u es).call = some c) :
    c.tid ≠ pid1 → childExecutable s c.tid = some 4 → (c.nr = 0 ∨ c.nr = 19) →
    ∃ f, (Edge.mk s d u es).callFile c = some f ∧ ChildEngineFile (c.args.arg1.setWidth 32).toNat f := by
  obtain ⟨ans, reply, _⟩ | ⟨ans, resume⟩ := Contracts.Attempt.call_cases observed
  · change d = .reply ans at reply
    subst d
    exact ChildFds.readReplyAt_of_replay replay mi step observed
  · change d = .resume c.tid ans at resume
    subst d
    exact ChildFds.readResumeAt mi (ChildFds.blockedReadPipe_of_invariant inv mi) observed

end ProvableZdr.Gate.Proof.CallPolicy
