import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ParkedAccess

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Contracts.Wire Sub.KfFields.ParentSession Pid1OpenSites

private theorem parentReply {h s w u es answers} (inv : Invariant installed h s w)
    (cur : s.external.current = some pid1) (step : Engine.step P s (.reply answers) = .next u es) :
    ParkedAccess u := by
  intro t en wait key f found phase nr head opened
  have mi := inv.machineInv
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
      obtain ⟨handled,noExec⟩ := Pid1Phase.handler_kept inv mi atCall ran
      have blocked := CallPolicy.completionBlocked finish handled.2.1 ⟨handled.2.2,noExec rfl⟩ found phase
      have num : Engine.syscallNumber call.entry.context = 0 := ent ▸ nr
      exact parkedAtReply mi call num (num ▸ ran) blocked finish found phase nr head opened
  · obtain ⟨_,procs⟩ := mi.procs
    have valid := procs.tasks
    simp [KernelData.tasksValid,KernelData.currentTask?,cur,row,prior] at valid
  · exact (mi.pid1Ctx.not_interrupted row interrupted).elim

private theorem parkedStep {h s w d u es} (inv : Invariant installed h s w) (old : ParkedAccess s)
    (accepted : Engine.step P s d = .next u es) : ParkedAccess u := by
  intro t en wait key f found phase nr head opened
  by_cases reply : ∃ a, d = .reply a ∧ s.external.current = some pid1
  · obtain ⟨a,rfl,cur⟩ := reply
    exact parentReply inv cur accepted found phase nr head opened
  have mi := inv.machineInv
  have skip : fdReply ⟨s,d,u,es⟩ = none := by
    cases d <;> try rfl
    case reply a => exact ite_eq_right (fun cur => reply ⟨a,rfl,cur⟩)
  have tables := fdsEq_of_skip descriptorFrame inv mi accepted skip
  have prior {b entry reason} (was : s.external.task? pid1 = some b) (blocked : b.phase = .blocked entry reason)
      (zero : Engine.syscallNumber entry.context = 0) (first : reason.references.head? = some key) : f.Readable := by
    obtain ⟨tbl,fd,ent,tab,slot,rfl⟩ := Quiet.Handlers.PipeWaitSlots.parentHeads
      descriptorFrame inv inv.sourceFacts was blocked (.inl zero) first
    obtain ⟨file,atFile,flags,_⟩ := tables.openBack _ _ _ _ _ was tab slot opened
    exact ChildReadEnds.readable_of_status flags (old was blocked zero first atFile)
  by_cases active : ∃ a, d = .resume pid1 a
  · obtain ⟨a,rfl⟩ := active
    obtain ⟨_,_,actor,entry,reason,_,_,was,ph,history,_,_⟩ := (KernelFrame.resume mi accepted).trace
    have same := (history.self t found).2.2.1 en (.inl ⟨wait,phase⟩)
    have ref := (Extra.KernelStop.pid1_retry_references mi was ph accepted found phase).1
    exact prior was ph (same ▸ nr) (ref.trans head)
  · obtain ⟨b,was,blocked⟩ :=
      (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWaitSource
        ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWaitSlots.passive_wait)
          inv mi accepted found phase head (fun a eq cur => reply ⟨a,eq,cur⟩) (fun a eq => active ⟨a,eq⟩)
    exact prior was blocked nr head

/-- Parking and reblocking both preserve read access to the original description. -/
theorem parkedReadAccess {h s w} (inv : Invariant installed h s w) : ParkedAccess s :=
  SourceFacts.carried (X := fun _ s => ParkedAccess s) (by
    intro b s _ loaded t en wait key f found phase
    obtain ⟨init,row,user⟩ := (boot_pid1_process loaded).2
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at user
    contradiction) (fun arch _ old accepted => parkedStep arch old accepted) inv inv.sourceFacts

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
