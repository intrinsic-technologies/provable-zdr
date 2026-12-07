import ProvableZdr.Gate.Proof.Sub.ChildExec.StatusLedgerBack
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWaitSource
import ProvableZdr.Gate.Contracts.Attempt.History

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.ExecIsolation Sub.Pid1OpenSites

/-- At a marker read, PID 1 actually holds a descriptor on the status pipe.
A resumed read looks up the open description pinned by the wait. -/
theorem markerRead_holds_pipe {h w} {e : Edge} {id bs}
    (inv : Invariant installed h e.before w) (read : Contracts.Attempt.MarkerRead e id bs) :
    ExecPipes.Pid1HoldsPipe e.before id := by
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨c,f,seen,who,zero,_,file,target,_⟩ := read
  cases d with
  | reply _ =>
    change descriptorFile? s c.tid _ = some f at file
    rw [who] at file
    exact ⟨_,f,file,target⟩
  | resume tid ans =>
    obtain ⟨sel,t,entry,wait,hit,blocked,nr,_,_⟩ := Contracts.Attempt.call_resume rfl seen
    cases sel.symm.trans who
    have num : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq (nr.symm.trans zero)
    simp only [Edge.callFile,hit,Option.bind_eq_bind,Option.bind_some,Task.heldWait,blocked] at file
    obtain ⟨ref,head,opened⟩ := Option.bind_eq_some_iff.mp file
    have frame : Pid1FdsFrame := fun inv mi => KernelFrame.pid1Fds_frame_at inv mi
      (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv inv.sourceFacts.prefixMachine)
    obtain ⟨table,n,desc,tab,slot,eq⟩ :=
      Quiet.Handlers.PipeWaitSlots.parentHeads frame inv inv.sourceFacts hit blocked (.inl num) head
    refine ⟨n,f,?_,target⟩
    simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff]
    exact ⟨t,hit,table,tab,desc,slot,eq ▸ opened⟩
  | _ => cases seen

/-- Reading a physical pipe descriptor and reading its recorded slot give the
same pipe identity even if the open description's other fields changed. -/
theorem held_iff_pipeSlot {h s w id} (inv : Invariant installed h s w) :
    ExecPipes.Pid1HoldsPipe s id ↔ ∃ n, PipeSlotAt h n id := by
  have frame : Pid1FdsFrame := fun inv mi => KernelFrame.pid1Fds_frame_at inv mi
    (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv inv.sourceFacts.prefixMachine)
  have agree := Sub.Pid1FdSources.agreesAt frame inv inv.sourceFacts
  constructor
  · rintro ⟨n,f,found,tgt⟩
    have look := found
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at look
    obtain ⟨t,row,tab,seen,_,_,_⟩ := look
    obtain ⟨g,slot⟩ := agree.ledger_of_held row seen found
    obtain ⟨v,hit,_,keep⟩ := agree.held n g slot
    cases Option.some.inj (hit.symm.trans found)
    exact ⟨n,g,slot,pipe_kept_back (tgt ▸ keep)⟩
  · rintro ⟨n,g,slot,tgt⟩
    obtain ⟨f,found,_,keep⟩ := agree.held n g slot
    exact ⟨n,f,found,pipe_kept (tgt ▸ keep)⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec
