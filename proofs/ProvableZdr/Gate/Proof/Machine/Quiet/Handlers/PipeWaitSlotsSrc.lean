import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWaitSource
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedStep
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `parentHeads` from the source facts alone

`PipeWaitSlots.parentHeads` takes the global descriptor frame `Pid1FdsFrame` (backing at every
reached state). Inside `SourceFacts.carried` each step sees the source facts of its own prefix, so
the backing at the step's source comes from `AllEntriesBacked.of_prefix`, and
`KernelFrame.pid1Fds_frame_at` gives the frame at that one edge.

* `KernelFrame.AllEntriesBacked.of_sourceFacts`: backing at a state with source facts.
* `Sub.Pid1OpenSites.fdsEq_of_skip_at`: a copy of `fdsEq_of_skip` with the backing at the edge's
  source in place of `frame : Pid1FdsFrame`; `fdsEq_of_skip_src` takes the source facts.
* `PipeWaitSlots.parentHeads_src`: `parentHeads` with no frame premise. Its step is a copy of
  `PipeWaitSource.step`/`parent_reply` with the same replacement.
* `PipeWaitSlots.pipeWaitRetained_of_source_src`: `pipeWaitRetained_of_source` with no frame
  premise.
-/

namespace ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Every open entry is backed at a state that carries the source facts of its history. -/
theorem of_sourceFacts {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    AllEntriesBacked s.external :=
  of_prefix inv.reached inv src.prefixMachine

end ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Reply
open ForkHistory

/-- Copy of `fdsEq_of_skip`: an accepted edge that the ledger skips keeps PID 1's table, with the
frame for replies and resumes taken at this edge from the backing at its source. -/
theorem fdsEq_of_skip_at {h : List Edge} {s : KernelState} {w : Cursor}
    {d : Decision} {u : KernelState} {es : List Event}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (backed : KernelFrame.AllEntriesBacked s.external)
    (step : Engine.step P s d = .next u es) (completed : fdReply ⟨s, d, u, es⟩ = none) :
    Pid1FdsEq s.external u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  have skip := noPid1FdCompletion_of_fdReply (e := ⟨s, d, u, es⟩) mi completed
  cases d with
  | run inputs => exact (Pid1FdsEq.TablesOpenEq.run mi step).toPid1FdsEq
  | schedule tid =>
    exact (Pid1FdsEq.TablesOpenEq.schedule
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).toPid1FdsEq
  | network id event => exact Pid1FdsEq.pid1FdsEq_network step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction
  | reply answers =>
    exact KernelFrame.pid1Fds_frame_at inv mi backed step (.inl ⟨answers, rfl⟩) skip
  | resume tid answers =>
    exact KernelFrame.pid1Fds_frame_at inv mi backed step (.inr ⟨tid, answers, rfl⟩) skip

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWaitSlots
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Contracts.Wire Sub.KfFields.ParentSession Sub.Pid1OpenSites

/-- Copy of `PipeWaitSource.parent_reply` with the frame taken at this edge. -/
private theorem parent_reply_at {h s w u es answers}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (backed : KernelFrame.AllEntriesBacked s.external) (cur : s.external.current = some pid1)
    (step : Engine.step P s (.reply answers) = .next u es) : ParentHeads u := by
  intro t e wait f found phase number head
  obtain ⟨old,row,pending | ⟨_,prior⟩ | ⟨_,interrupted⟩⟩ :=
    carried_before_block (Pid1Phase.reply inv mi step) found phase
  · obtain ⟨call,atCall,_,ent⟩ := pendingSyscall?_of cur row pending
    have allow := mi.pid1.pid1Process.seccomp call
    have finish := step
    simp only [Engine.step,cur,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
      atCall,Engine.replySyscall,allow] at finish
    cases ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
    | error stop => rw [ran] at finish; cases stop <;> contradiction
    | ok r =>
      rw [ran] at finish
      obtain ⟨handled, noExec⟩ := Pid1Phase.handler_kept inv mi atCall ran
      have blocked := CallPolicy.completionBlocked finish handled.2.1 ⟨handled.2.2,noExec rfl⟩ found phase
      rw [← ent] at number
      rcases number with rd | wr
      · exact read_reply mi call rd (rd ▸ ran) blocked finish found phase head
      · have eq := KernelFrame.pid1Fds_frame_at inv mi backed step (.inl ⟨answers,rfl⟩) (by
          intro _ other _ hit
          cases Option.some.inj (atCall.symm.trans hit)
          rw [wr]
          decide)
        exact write_reply mi call wr (wr ▸ ran) blocked finish eq found phase head
  · obtain ⟨_,procs⟩ := mi.procs
    have valid := procs.tasks
    simp [KernelData.tasksValid,KernelData.currentTask?,cur,row,prior] at valid
  · exact (mi.pid1Ctx.not_interrupted row interrupted).elim

/-- Copy of `PipeWaitSource.step` with the frame taken at this edge. -/
private theorem step_at {h s w d u es}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (backed : KernelFrame.AllEntriesBacked s.external) (old : ParentHeads s)
    (accepted : Engine.step P s d = .next u es) : ParentHeads u := by
  intro t e wait f found phase nr head
  by_cases reply : ∃ a, d = .reply a ∧ s.external.current = some pid1
  · obtain ⟨a,rfl,cur⟩ := reply
    exact parent_reply_at inv mi backed cur accepted found phase nr head
  have skip : fdReply ⟨s,d,u,es⟩ = none := by
    cases d <;> try rfl
    case reply a => exact ite_eq_right (fun cur => reply ⟨a,rfl,cur⟩)
  have tables := fdsEq_of_skip_at inv mi backed accepted skip
  by_cases active : ∃ a, d = .resume pid1 a
  · obtain ⟨a,rfl⟩ := active
    obtain ⟨_,_,actor,entry,prior,_,_,was,ph,history,_,_⟩ := (KernelFrame.resume mi accepted).trace
    have same := (history.self t found).2.2.1 e (.inl ⟨wait,phase⟩)
    have ref := (Extra.KernelStop.pid1_retry_references mi was ph accepted found phase).1
    apply OwnSlot.forth tables was found
    exact old was ph (same ▸ nr) (ref.trans head)
  · obtain ⟨b,was,prior⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWaitSource
      ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWaitSlots.passive_wait) inv mi accepted found phase head
      (fun a eq cur => reply ⟨a,eq,cur⟩) (fun a eq => active ⟨a,eq⟩)
    exact OwnSlot.forth tables was found (old was prior nr head)

/-- A blocked scalar transfer of PID 1 keeps its first reference in its own table, from the
source facts alone (no `Pid1FdsFrame` premise). -/
theorem parentHeads_src {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : ParentHeads s :=
  SourceFacts.carried (X := fun _ s => ParentHeads s) (by
    intro b s _ loaded t e wait f found phase
    obtain ⟨init,row,user⟩ := (boot_pid1_process loaded).2
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at user
    contradiction) (fun arch facts old accepted =>
      step_at arch facts.machine (KernelFrame.AllEntriesBacked.of_sourceFacts arch facts) old accepted)
    inv src

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWaitSlots
