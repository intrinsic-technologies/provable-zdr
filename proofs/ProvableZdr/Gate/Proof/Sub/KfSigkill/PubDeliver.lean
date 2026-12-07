import ProvableZdr.Gate.Proof.Faithful.PublicationRows
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReady

/-! # Publication rows through syscall completion and signal delivery

`Frame.Publication.Rows` through `Engine.completeSyscall` under `Files.DeliveryReady`: the
template is `SigReady.lean` with `Rows` in place of `SigStep`. A dequeue keeps both exit fields; a
fatal default action of a child group is `startGroupExitMembers` (`staged_rows`); a fatal signal to
namespace init is a gap at the root namespace (`Files.fatal_init`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Walk
open ProvableZdr.Gate.Proof.Frame.Publication

theorem rows_modifyTask {base k : KernelData} (prior : Rows base k) (tid : Tid)
    (f : Task → Task) (process : ∀ t, (f t).process = t.process) :
    Rows base (k.modifyTask tid f) := by
  apply prior.of_views
  · intro q
    rw [task?_modifyTask]
    split
    · subst q
      cases k.task? tid <;> simp [process]
    · rfl
  · intro q p hit
    change k.processes[q]? = some p at hit
    exact ⟨p, hit, rfl, rfl⟩

theorem rows_modifyProcess {base k : KernelData} (prior : Rows base k) (pid : ProcessId)
    (f : Process → Process) (fields : ∀ p, (f p).groupExit = p.groupExit ∧
      (f p).leaderExitStatus = p.leaderExitStatus) :
    Rows base (k.modifyProcess pid f) := by
  apply prior.of_views
  · intro q
    rfl
  · intro q p hit
    rw [Procs.process?_modifyProcess] at hit
    split at hit
    · subst q
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨old, was, (fields old).1.symm, (fields old).2.symm⟩
    · exact ⟨p, hit, rfl, rfl⟩

private theorem dequeue_rows {base k : KernelData} {tid : Tid} {task : Task}
    (prior : Rows base k) (found : k.task? tid = some task) (info : Signal.Info) :
    Rows base (dequeueSignal k tid task info) := by
  unfold dequeueSignal
  dsimp only
  split
  · refine rows_modifyTask ?_ tid _ (fun _ => rfl)
    exact prior.set found {task with pendingSignals := task.pendingSignals.erase info} rfl
  · refine rows_modifyTask ?_ tid _ (fun _ => rfl)
    exact rows_modifyProcess prior task.process
      (fun p => {p with sharedPending := p.sharedPending.erase info}) (fun _ => ⟨rfl, rfl⟩)

/-- The rseq refresh on the return to user mode keeps every task's group and every process. -/
private theorem onUserReturn_rows {base : KernelData} {result : Step.Result} {u : KernelState}
    {tid : Tid} {es} (done : Rseq.onUserReturn tid result = .next u es) :
    ∃ mid, result = .next mid es ∧ (Rows base mid.external → Rows base u.external) := by
  cases result <;> try contradiction
  rename_i mid events
  simp only [Rseq.onUserReturn] at done
  cases ref : Rseq.refreshIfNotified mid.external tid with
  | error stop => rw [ref] at done; cases stop <;> contradiction
  | ok k =>
    rw [ref] at done
    cases done
    refine ⟨mid, rfl, fun prior => ?_⟩
    unfold Rseq.refreshIfNotified at ref
    split at ref
    · have distinct : tid ≠ (⟨tid.val+1⟩ : Tid) := by
        intro eq
        have bad := congrArg Tid.val eq
        change tid.val = tid.val+1 at bad
        omega
      have procs : k.processes = mid.external.processes :=
        congrArg Prod.fst (rseq_refresh_other distinct ref).1
      apply prior.of_views
      · intro q
        simpa only [Option.map_map, Function.comp_def, taskSignalView] using
          congrArg (Option.map (fun x => x.2.1)) (rseq_refresh_view (q := q) ref)
      · intro q p hit
        exact ⟨p, by simpa only [KernelData.process?, procs] using hit, rfl, rfl⟩
    · cases ref; exact prior

private theorem zero_rows {base : KernelData} {s u : KernelState} {tid : Tid}
    (prior : Rows base s.external) {events after interrupted growths}
    (step : Engine.deliverSignalsUpTo P 0 s tid events interrupted growths = .next u after) :
    Rows base u.external := by
  let cleared := s.external.modifyTask tid fun t => {t with sharedSignalWake := false}
  let next := if (s.external.task? tid).any (·.sharedSignalWake) then cleared else s.external
  have ext : u.external = next := by
    change (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := next} events interrupted = .next u after at step
    cases interrupted with
    | none => cases step; rfl
    | some pair => obtain ⟨number, code⟩ := pair; cases step; rfl
  rw [ext]
  dsimp only [next]
  split
  · exact rows_modifyTask prior tid _ (fun _ => rfl)
  · exact prior

/-- A staged group exit of a group whose leader status is unset keeps the rows. -/
theorem staged_rows {base k : KernelData} (prior : Rows base k) (pid : ProcessId)
    (proc : Process) (status : ExitStatus)
    (found : k.process? pid = some proc) (live : proc.leaderExitStatus = none) :
    Rows base (startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  have frame := ScheduleRows.group_exit k pid proc status (k.threadsInOrder pid)
  refine ⟨fun q st pub => prior.retained q st
      (staged_keeps_published _ _ _ _ found live q st pub), ?_⟩
  intro tid task p present group
  have eq := frame.tasks tid
  rw [present] at eq
  obtain ⟨t, was, same⟩ := Option.map_eq_some_iff.mp eq.symm
  have ident : t.process = task.process := congrArg (·.1) same
  have lead := startGroupExit_leader k pid task.process proc status (k.threadsInOrder pid)
  rw [group] at lead
  obtain ⟨old, oldHit, oldSame⟩ := Option.map_eq_some_iff.mp lead.symm
  rw [← oldSame]
  exact prior.live tid t old was (by rw [ident]; exact oldHit)

private theorem up_to_rows (base : KernelData) (fuel : Nat) {s u : KernelState} {tid : Tid}
    (prior : Rows base s.external) (ready : Files.DeliveryReady s.external)
    {events interrupted growths after}
    (edge : Engine.deliverSignalsUpTo P fuel s tid events interrupted growths = .next u after) :
    Rows base u.external := by
  induction fuel generalizing s with
  | zero => exact zero_rows prior edge
  | succ fuel ih =>
    cases found : s.external.task? tid with
    | none =>
      have same : Engine.deliverSignalsUpTo P (fuel+1) s tid events interrupted growths =
          Engine.deliverSignalsUpTo P 0 s tid events interrupted growths := by
        simp [Engine.deliverSignalsUpTo, found]
      rw [same] at edge
      exact zero_rows prior edge
    | some task =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none => rw [delivery_no_candidate found chosen] at edge; exact zero_rows prior edge
    | some info =>
    cases group : s.external.process? task.process with
    | none => simp [Engine.deliverSignalsUpTo, found, chosen, group] at edge
    | some proc =>
    let mid : KernelState := {s with external := dequeueSignal s.external tid task info}
    have deq : Rows base mid.external := dequeue_rows prior found info
    have readyMid : Files.DeliveryReady mid.external :=
      (Files.dequeue_signal_frame (info := info) ready found).2
    cases ignored : (proc.action info.number).ignores info.number with
    | true =>
      rw [(delivery_ignored_branch found group chosen ignored fuel events interrupted growths).1] at edge
      exact ih deq readyMid edge
    | false =>
      have defaulted : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ group info.number with d | ig
        · exact d
        · simp [Signal.Action.ignores, ig] at ignored
      rw [delivery_default_branch found group chosen ignored defaulted fuel events interrupted growths] at edge
      by_cases dropped : (mid.external.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [if_pos dropped] at edge
        exact ih deq readyMid edge
      · rw [if_neg dropped] at edge
        cases action : Signal.defaultAction info.number with
        | ignore | stop => rw [action] at edge; cases edge
        | terminate core =>
          rw [action] at edge
          obtain ⟨t, p, ht, hp, ident, _, _, _⟩ := dequeue_queue_origin found group info
          by_cases init : task.process = .namespaceInit
          · rw [init] at edge
            exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init)
              readyMid.root edge).elim
          obtain ⟨ue, _⟩ := child_fatal_ready (s := mid) readyMid init hp _ _ _ edge
          rw [ue]
          exact staged_rows deq task.process p (.killed info.number core) hp
            (deq.live tid t p ht (by rw [ident]; exact hp))

/-- `deliverSignals` of any task under `DeliveryReady` keeps the rows. -/
theorem deliverSignals_pub {base : KernelData} {s u : KernelState} {tid : Tid}
    (prior : Rows base s.external) (ready : Files.DeliveryReady s.external)
    {events interrupted growths es}
    (edge : Engine.deliverSignals P s tid events interrupted growths = .next u es) :
    Rows base u.external := by
  unfold Engine.deliverSignals at edge
  obtain ⟨mid, scan, ret⟩ := onUserReturn_rows (base := base) edge
  apply ret
  split at scan
  · split at scan
    · exact up_to_rows base _ prior ready scan
    · rw [KernelFrame.finish_external scan]; exact prior
  · rw [KernelFrame.finish_external scan]; exact prior

/-- Completing a syscall under `DeliveryReady` at the handler's kernel keeps the rows. -/
theorem completeSyscall_pub {base : KernelData} {s u : KernelState} {tid : Tid} {r : Syscalls.Result} {es}
    (rows : Rows base r.kernel) (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ c f, r.outcome ≠ .restores c f)
    (completed : Engine.completeSyscall P s tid r = .next u es) : Rows base u.external := by
  cases out : r.outcome with
  | returns v =>
    obtain ⟨call, _, _, _, delivery⟩ := completeSyscall_return_delivery out completed
    have hit : r.kernel.task? tid = some call.task := Option.eq_some_of_isSome call.present
    refine deliverSignals_pub ?_ ?_ delivery
    · exact rows.set hit {call.task with phase := .user} rfl
    · refine ⟨ready.root, ?_, ready.actions⟩
      change ((r.kernel.setTask tid {call.task with phase := .user}).task? pid1).map _ = _
      rw [LinuxUserProofs.task?_setTask]
      split
      · rename_i eq
        subst eq
        have old := ready.init
        rw [hit] at old
        exact old
      · exact ready.init
  | executes e sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at completed
    split at completed <;> try contradiction
    split at completed <;> try contradiction
    split at completed <;> try contradiction
    exact deliverSignals_pub rows ready completed
  | restores c f => exact absurd out (noRestore c f)
  | blocked =>
    obtain ⟨pv, tv⟩ := completeSyscall_blocked_signalView out completed
    have procs : u.external.processes = r.kernel.processes := congrArg Prod.fst pv
    apply rows.of_views
    · intro q
      simpa only [Option.map_map, Function.comp_def, taskSignalView] using
        congrArg (Option.map Prod.fst) (tv q)
    · intro q p hit
      exact ⟨p, by simpa only [KernelData.process?, procs] using hit, rfl, rfl⟩
  | exits =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    repeat' (first | contradiction | split at completed)
    cases completed
    exact rows

end ProvableZdr.Gate.Proof.KfSigkill
