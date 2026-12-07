import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsRetry
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSigExec
import ProvableZdr.Gate.Contracts.Wire.ReadWaitDecision
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ArmReadWait
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.PhaseWindows Contracts Contracts.Wire

/-- A child reply preserves PID 1's phase, using the signal dispositions at this source.
The allocation and I/O rows take the source machine facts directly. -/
private theorem armChildReply {h s w u answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (empty : Sub.MTruncate.InitSig.InitSignalsEmpty s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (off : s.external.current ≠ some pid1) : Pid1PhaseSame s.external u.external := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran finished _ _ _ noRestore =>
    have peer : tid ≠ pid1 := fun eq => off (eq ▸ call.selected)
    apply (KernelFrame.child_completion_pid1_exact (handler_ctx mi call peer ran) peer noRestore finished).trans
    have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
        n ∈ [2,3,8,9,10,11,12,16,33,34,117,119,158,218,302] ∨ n ∈ [0,1,19,20] ∨ n = 231 ∨ n = 59 := by decide
    rcases census _ (mi.childCalls.pending_number peer call) with ordinary | io | exit | exec
    · exact Sub.KfFields.ParentRaw.ordinary mi call peer ordinary ran
    · exact childIoPhase inv mi peer io ran
    · exact exit_group_exact inv mi empty call (BitVec.eq_of_toNat_eq exit) ran
    · exact Sub.KfFields.ParentRaw.execve mi call peer (BitVec.eq_of_toNat_eq exec) ran
  | @exit tid task work r current found phase ran finished _ _ _ _ _ outcome _ =>
    have peer : tid ≠ pid1 := fun eq => off (eq ▸ current)
    obtain ⟨same, ctx⟩ := exit_row mi empty peer current found phase ran
    exact (KernelFrame.child_completion_pid1_exact ctx peer outcome.1 finished).trans same
  | @start tid task ctx addr r current found phase ran done_ _ _ started tasks _ _ _ _ =>
    have peer : tid ≠ pid1 := fun eq => off (eq ▸ current)
    have readyR : Files.DeliveryReady r.kernel :=
      started.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    have keep : (r.kernel.modifyTask tid fun t => {t with phase := .user}).task? pid1 =
        r.kernel.task? pid1 := by
      rw [task?_modifyTask]
      simp [peer]
    have ready' : Files.DeliveryReady (r.kernel.modifyTask tid fun t => {t with phase := .user}) :=
      ⟨readyR.root, by rw [keep]; exact readyR.init, readyR.actions⟩
    have otherProc : ∀ tk, (r.kernel.modifyTask tid fun t => {t with phase := .user}).task? tid =
        some tk → tk.process ≠ .namespaceInit := by
      intro tk got
      have was : r.kernel.task? tid = s.external.task? tid := by
        simp only [KernelData.task?, tasks]
      rw [task?_modifyTask] at got
      simp only [ite_true, was, found, Option.map_some, Option.some.injEq] at got
      subst got
      obtain ⟨_, facts⟩ := mi.procs
      change task.process ≠ .namespaceInit
      rw [facts.leaders tid task found]
      intro eq
      exact peer (congrArg ProcessId.leaderTid eq)
    have ex := Census.phaseExact_deliverSignals
      (s := {ctx.installUser s with external := r.kernel.modifyTask tid fun t => {t with phase := .user}})
      ready' peer otherProc done_
    have before : (r.kernel.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
      simp only [KernelData.task?, tasks]
    exact ex.1.trans ((congrArg (Option.map Task.phase) keep).trans before)

/-- Any other actor preserves the wait from which the next read will resume. -/
theorem armReadPeerWait {h s w d u es t entry wait} (inv : Invariant installed h s w)
    (mi : MachineInv s) (empty : Sub.MTruncate.InitSig.InitSignalsEmpty s)
    (step : Engine.step P s d = .next u es) (found : u.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait) (nr : Engine.syscallNumber entry.context = 0)
    (missed : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 0) :
    ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait := by
  have unchanged (same : Pid1PhaseSame s.external u.external) :
      ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait := by
    apply Option.map_eq_some_iff.mp
    exact same.symm.trans (by rw [found]; exact congrArg some phase)
  cases d with
  | reply a =>
    apply unchanged (armChildReply inv mi empty step ?_)
    intro current
    obtain ⟨c,call,parent,n⟩ := blocked_read_parent_reply mi current (Pid1Phase.reply inv mi step) found phase nr
    exact missed c call parent n
  | resume tid a =>
    apply unchanged (childRetryPhase inv mi ?_ step)
    rintro rfl
    obtain ⟨c,call,parent,n⟩ := blocked_read_parent_resume (Pid1Phase.resume inv mi step) step found phase nr
    exact missed c call parent n
  | run i => exact Coverage.WaitsKept.run mi step _ _ _ ⟨_,found,phase⟩
  | schedule tid =>
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    exact (ScheduleRows.schedule ready step).waits _ _ _ ⟨_,found,phase⟩
  | network id event =>
    have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
    have same := congrArg (fun k : KernelState => k.external.task? pid1) view
    exact ⟨t,same ▸ found,phase⟩
  | trigger file answers => exact (Pid1Phase.trigger inv mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi step).elim

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
