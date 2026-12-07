import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentReplyStep
import ProvableZdr.Gate.Proof.Sub.ChildSetup.TransferChannels
import ProvableZdr.Gate.Proof.Sub.ChildSetup.OrdinaryChannels
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentOpenClose
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentAllocateChannels
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ExecDeath
import ProvableZdr.Gate.Proof.Sub.ChildSetup.PendingStep
import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerReturn
import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetryStep
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack

/-- Kernel decisions whose surviving gate row still needs a physical transition. -/
inductive KernelCase (s u : KernelState) (es : List Event) : Decision → Prop where
  | fork {a args n} (call : KernelData.PendingSyscall s.external pid1) : s.external.pendingSyscall? pid1 = some call →
      Engine.syscallNumber call.entry.context = 57 → (Edge.mk s (.reply a) u es).call = some ⟨pid1,57,args,some n⟩ →
      0 < n → KernelCase s u es (.reply a)

theorem childTrack_kernel {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (nonrun : ∀ i, d ≠ .run i) (step : Engine.step P s d = .next u es)
    (classified : StepCase h s u es d → ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u)
    (rest : KernelCase s u es d → ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u) :
    ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u := by
  by_cases known : StepCase h s u es d
  · exact classified known
  by_cases engine : ∃ tid, tid ≠ pid1 ∧ RecordedPhase h s tid .engine
  · obtain ⟨_,other,record⟩ := engine
    exact childTrack_engine_nonrun inv src other record nonrun step
  by_cases exiting : ∃ tid t work, tid ≠ pid1 ∧ s.external.task? tid = some t ∧ t.phase = .exiting work
  · obtain ⟨_,_,_,other,row,phase⟩ := exiting
    exact childTrack_exiting_nonrun inv src other row phase nonrun step
  have gate {tid r} (other : tid ≠ pid1) (saved : taskResume? s tid = some r) : childExecutable s tid ≠ some 4 :=
    fun image => engine ⟨tid,other,record_engine_of_resume inv src.machine src.extra.childTrack other image saved⟩
  cases d with
  | run i => exact (nonrun i rfl).elim
  | trigger id a => exact classified (.trigger id a)
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact classified (.reap pid)
  | network id ev => exact classified (.network id ev)
  | schedule tid => exact child_schedule inv src engine exiting (fun cur => known (.current cur)) step
  | resume tid a =>
    by_cases parent : tid = pid1
    · subst tid; exact child_parent_resume inv src engine exiting step
    obtain ⟨_,_,task,entry,wait,_,_,row,phase,_⟩ := (KernelFrame.resume src.machine step).trace
    have saved : taskResume? s tid = some ⟨true, entry.returnPoint.rip.toNat, entry.context⟩ := by
      simp [taskResume?, row, phase]
    have image := gate parent saved
    rcases childWait_of_blocked src.extra.childTrack inv.endpoint.refined.lifetime.domain parent image row phase with
      ⟨_,rfl⟩ | ⟨nr,_,_,_,_,rfl⟩
    · exact classified (.pauseResume parent image row phase)
    · exact child_marker_resume inv src parent image row phase nr step
  | reply a =>
    cases KernelFrame.reply src.machine step with
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
    | @exit tid t work r cur row phase =>
      have other : tid ≠ pid1 := by
        rintro rfl
        obtain ⟨p,atInit,_,alive,_⟩ := src.machine.pid1.pid1Process.task
        cases Option.some.inj (row.symm.trans atInit)
        simp [Task.exitWork,phase] at alive
      exact (exiting ⟨tid,t,work,other,row,phase⟩).elim
    | @syscall tid call r pending ran done_ =>
      by_cases parent : tid = pid1
      · subst tid
        by_cases fork : Engine.syscallNumber call.entry.context = 57
        · by_cases fresh : ∃ args n, (Edge.mk s (.reply a) u es).call = some ⟨pid1,57,args,some n⟩ ∧ 0 < n
          · obtain ⟨_,_,seen,pos⟩ := fresh
            exact rest (.fork call pending fork seen pos)
          · exact classified (.parentFork call pending fork (fun args n seen pos => (fresh ⟨args,n,seen,pos⟩).elim))
        · by_cases simple : (Engine.syscallNumber call.entry.context).toNat ∈ [9,16,34,42,61,62,228,230,318]
          · apply child_parent_reply_of_channels inv src engine exiting call pending fork ran done_ step
            exact fun _ _ _ _ found => (OrdinaryChannels.process inv src.machine call simple ran).peer found
          · obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
            have allowed := (src.machine.pid1Ctx.pending found phase).choose_spec.2.1.allowed
            have listed := (show
              ∀ n ∈ ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat),
                n ∉ [9,16,34,42,61,62,228,230,318] → n ≠ 57 → n ∈ [0,1] ∨ n = 2 ∨ n = 3 ∨ n ∈ [41,293] by decide) _ allowed simple
              (fun eq => fork (BitVec.eq_of_toNat_eq eq))
            rcases listed with io|opens|closes|allocates
            · apply child_parent_reply_of_channels inv src engine exiting call pending fork ran done_ step
              have saved := TransferChannels.transfer src.machine (src.extra.prefixData src.machine).bssValid call io ran
              exact fun _ _ _ _ hit => saved.peer hit
            · apply child_parent_reply_of_channels inv src engine exiting call pending fork ran done_ step
              exact fun _ _ other _ hit => parent_open_channels src.machine other call hit
                ((BitVec.eq_of_toNat_eq (y := 2#64) opens) ▸ ran)
            · apply child_parent_reply_of_channels inv src engine exiting call pending fork ran done_ step
              exact fun _ _ other _ hit => parent_close_channels src.machine other call hit
                ((BitVec.eq_of_toNat_eq (y := 3#64) closes) ▸ ran)
            · apply child_parent_reply_of_channels inv src engine exiting call pending fork ran done_ step
              exact fun _ _ other _ hit => ParentAllocateChannels.allocation src.machine other call hit allocates ran
      have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
      have image := gate parent saved
      by_cases admin : Engine.syscallNumber call.entry.context ∈ ([33,117,119,34] : List (BitVec 64))
      · exact classified (.childReply call parent pending admin)
      have listed := (src.machine.childCalls.gate.pending tid parent call image).allowed
      have excluded : (Engine.syscallNumber call.entry.context).toNat ∉ [33,117,119,34] := by
        intro mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem admin
        rcases mem with eq | eq | eq | eq
        · exact admin (.inl (BitVec.eq_of_toNat_eq eq))
        · exact admin (.inr (.inl (BitVec.eq_of_toNat_eq eq)))
        · exact admin (.inr (.inr (.inl (BitVec.eq_of_toNat_eq eq))))
        · exact admin (.inr (.inr (.inr (BitVec.eq_of_toNat_eq eq))))
      have ns := (show ∀ n ∈ childGateNumbers, n ∉ [33,117,119,34] → n ∈ [1,59,231,302] by decide) _ listed excluded
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ns
      rcases ns with num | num | num | num
      · have nr : Engine.syscallNumber call.entry.context = 1 := BitVec.eq_of_toNat_eq num
        have listed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by rw [nr]; decide
        have ready := Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions
        obtain ⟨_, quiet⟩ := Handlers.closed ready src.machine.sockets (KernelFrame.callerTargets src.machine call)
          (KernelFrame.ioctlSite src.machine call) listed ran
        cases outcome : r.outcome with
        | blocked => exact child_marker_block inv src parent image call pending nr ran outcome done_ step
        | returns _ => exact child_marker_return inv src parent image call pending nr ran outcome done_ step
        | restores ctx fp => exact (quiet.1 ctx fp outcome).elim
        | executes ip sp => exact (quiet.2 ip sp outcome).elim
        | exits =>
          obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
            incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain parent (Option.get_mem call.present)
          have off := return_ne_dup (src.machine.childCalls.gate.pending tid parent call image) (by rw [nr]; decide)
          obtain ⟨j,rfl⟩ := reporter_of_saved (n := 1) walk.last saved off nr (by decide) (by decide) image
          have record : RecordedPhase h s tid (.reporter j) := ⟨pre,f,tail,p,cut,birth,live,walk⟩
          exact (record.exitReply (cause := .killed) trivial parent call.selected step trivial
            (exiting_target outcome done_)).childTrack
            (headerNoChild_step_of_run inv src.machine src.prefixMachine src.extra.transfers src.extra.childTrack.1
              (fun _ impossible => nomatch impossible) step)
      · have nr : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq num
        cases outcome : r.outcome with
        | returns val => exact child_exec_return inv src parent image call pending nr ran outcome step
        | executes ip sp => exact classified (child_exec_commit_case inv src parent image call pending nr ran outcome done_)
        | exits =>
          have path := (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.PendingStep
            ProvableZdr.Gate.Proof.Sub.ChildSetup.pendingPath) (n := 59) inv src parent image call nr (by decide) (by decide)
          exact child_exec_loader_death inv src parent image call nr
            (ExecDeath.event inv src parent path call pending nr ran outcome) outcome done_ step
        | blocked => exact (ExecIsolation.ExecReplyPathProof.not_blocked call src.machine nr ran outcome).elim
        | restores c fp => exact ((KernelFrame.childExecveFilesFilters src.machine call nr ran).2 c fp outcome).elim
      · exact classified (.reporterExit call parent image pending (BitVec.eq_of_toNat_eq num))
      · exact classified (child_limit_case inv src parent image call pending (BitVec.eq_of_toNat_eq num))

end ProvableZdr.Gate.Proof.Sub.ChildSetup
