import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Proof.Invariant.TimerRun
import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Proof.Machine.BlockedSession
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeFrame
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CryptoBridge CallSetup Pid1Prov Launch

/-- Observations shared across preparation instructions and silent scheduling decisions. -/
structure PrepKeeps (h g : List Edge) (s u : KernelState) : Prop where
  session : (monAt installed g).session = (monAt installed h).session
  attempts : (monAt installed g).attempts = (monAt installed h).attempts
  pipes : u.external.pipes = s.external.pipes
  files : ∀ {fd f id}, descriptorFile? s pid1 fd = some f → f.target = .pipe id →
    descriptorFile? u pid1 fd = some f

theorem PrepKeeps.refl (h s) : PrepKeeps h h s s := ⟨rfl,rfl,rfl,fun held _ => held⟩

theorem PrepKeeps.trans {a b c s t u} (ab : PrepKeeps a b s t) (bc : PrepKeeps b c t u) :
    PrepKeeps a c s u :=
  ⟨bc.session.trans ab.session,bc.attempts.trans ab.attempts,bc.pipes.trans ab.pipes,
    fun held pipe => bc.files (ab.files held pipe) pipe⟩

theorem PrepKeeps.of_view {h e w} (after : Invariant installed (h ++ [e]) e.after w)
    (view : PrepQuietView e.before e.after) (quiet : e.call = none) :
    PrepKeeps h (h ++ [e]) e.before e.after := by
  obtain ⟨session,attempts⟩ := monAt_silent_fields after quiet view.nsm
  exact ⟨session,attempts,view.pipes,fun held pipe => view.descriptorFile_pipe held pipe⟩

theorem PrepKeeps.solo {h s d u es w v}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (after : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (solo : Solo pid1 s)
    (step : Engine.step P s d = .next u es) : PrepKeeps h (h ++ [⟨s,d,u,es⟩]) s u := by
  by_cases run : ∃ j, d = .run j
  · obtain ⟨j,rfl⟩ := run
    have edits := KernelFrame.run_edits mi step
    have obs := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeFrame ProvableZdr.Gate.Proof.Pid1Prov.runPipes) edits
    obtain ⟨session,attempts⟩ := monAt_silent_fields after rfl (Receive.pid1_run_silent mi solo.current step).2
    refine ⟨session,attempts,congrArg Prod.fst obs,?_⟩
    intro fd f id held _
    have sel := selected_of_solo_prep solo
    rcases Census.pid1_run_row_or_syscall inv sel step with row | ⟨_,_,_,_,issue⟩
    · have table := Pid1BlockedSessionDescriptor.run_fileTables mi step
      have opened := Timerfd.sole_init_run_files ProvableZdr.Gate.FrameProofs.generatedPlatformFrame solo.only
        mi.pid1.pid1Process (fun p lookup => mi.defaultActions .namespaceInit p lookup) step
      simpa only [descriptorFile?,row.task,KernelData.fileTable?,show u.external.fileTables = _ from table,
        show u.external.openFiles = _ from opened] using held
    · obtain ⟨t,found,rfl,_⟩ := measuredSyscall_pending inv sel issue.site step
      simp only [descriptorFile?,Syscall.pending,task?_setTask,ite_true,found,Option.bind_eq_bind,Option.bind_some] at held ⊢
      simpa only [KernelData.fileTable?,KernelData.setTask] using held
  · obtain ⟨view,quiet,_⟩ := nonrun_solo_silent_prep mi solo (fun j eq => run ⟨j,eq⟩) step
    exact PrepKeeps.of_view after view quiet

/-- A solo task remains solo through decisions that execute no PID-1 instruction. -/
theorem PrepKeeps.passive {h s w pre t tail}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = pre ++ tail)
    (path : DispatcherPath t tail s) (solo : Solo pid1 t)
    (idle : ∀ x ∈ tail, parentInstruction x = none) : PrepKeeps pre h t s := by
  induction path generalizing pre with
  | nil => simpa [cut] using PrepKeeps.refl pre _
  | @cons t d u es rest s step _ path ih =>
    let e : Edge := ⟨t,d,u,es⟩
    have split : h = pre ++ e :: rest := cut
    have earlier := Pid1FdSources.src_at src split
    obtain ⟨_,after,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src split
    have sel := selected_of_solo_prep solo
    have skip : ∀ j, d ≠ .run j := by
      intro j ran
      have no := idle e List.mem_cons_self
      simp [e,parentInstruction,ran,sel.1,sel.2] at no
    obtain ⟨view,silent,_⟩ := nonrun_solo_silent_prep earlier.machine solo skip step
    exact (PrepKeeps.of_view after view silent).trans
      (ih inv src (by simpa [List.append_assoc] using split) (view.view.solo solo)
        (fun x hit => idle x (List.mem_cons_of_mem _ hit)))

/-- A pending preparation call remains untouched until its reply is accepted. -/
private theorem PrepKeeps.waiting {h s d u es v}
    (after : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (zombies : VM.NoExternalZombie s.external)
    (skip : ∀ a, d ≠ .reply a) (step : Engine.step P s d = .next u es) :
    PrepKeeps h (h ++ [⟨s,d,u,es⟩]) s u := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨view,nc,_⟩ := pending_nonreply_silent_prep mi call.selected found phase zombies skip step
  exact PrepKeeps.of_view after view nc

/-- A reply from the preparation stage returns to one of the three measured
syscall wrapper RETs. Every edge to another selected PC, or to a saved
context, preserves the observations above. -/
theorem prepKeeps_of_no_return {h s w d u es v}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (after : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (nextMi : MachineInv u)
    (stage : PrepStage h s) (step : Engine.step P s d = .next u es)
    (off : Control.selected u → u.RIP ∉ ([0x400117,0x400170,0x400234] : List (BitVec 64))) :
    PrepKeeps h (h ++ [⟨s,d,u,es⟩]) s u := by
  have solo (alone : Solo pid1 s) := PrepKeeps.solo inv mi after alone step
  cases stage with
  | pipes p =>
    cases p <;> first | exact solo ‹Solo pid1 s› | skip
    case inPipe2Pending which frame pending prior =>
      obtain ⟨c,_⟩ := pending.call
      apply PrepKeeps.waiting after mi c pending.zombies _ step
      intro a dec
      subst d
      obtain ⟨su,ret,_⟩ := pipe2_reply_step inv mi after nextMi which.fildes_cases pending step
      exact off (selected_of_solo_prep su) (by rw [ret]; decide)
  | inWritePending frame data =>
    obtain ⟨id,fd,count,⟨keys,i,q,phase,row,_,_,«slots»⟩,pending⟩ := data
    obtain ⟨c,_⟩ := pending.call
    apply PrepKeeps.waiting after mi c pending.zombies _ step
    intro a dec
    subst d
    obtain ⟨su,ret,_⟩ := pipe_write_reply_step inv mi after phase row («slots» rfl).2 pending step
    exact off (selected_of_solo_prep su) (by rw [ret]; decide)
  | inClosePending frame data =>
    obtain ⟨id,fd,⟨keys,i,q,phase,row,_,_,«slots»⟩,pending⟩ := data
    obtain ⟨c,_⟩ := pending.call
    apply PrepKeeps.waiting after mi c pending.zombies _ step
    intro a dec
    subst d
    obtain ⟨su,ret,_⟩ := pipe_close_reply_step inv mi after phase row («slots» rfl).2 pending step
    exact off (selected_of_solo_prep su) (by rw [ret]; decide)
  | format f => cases f with | f1 st => exact solo st.solo | f2 st => exact solo st.solo
  | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact solo st.solo
  | _ => exact solo ‹Solo pid1 s›

end ProvableZdr.Gate.Proof.Sub.ChildSetup
