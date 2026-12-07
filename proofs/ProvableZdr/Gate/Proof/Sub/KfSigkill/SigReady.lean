import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.SignalScan
import ProvableZdr.Gate.Proof.Files.CreateRun

/-! # `SigStep` through delivery under `Files.DeliveryReady`

`deliverSignals_sig` needs a child task or nothing pending. Here the main proof's `Files.DeliveryReady`
suffices for any task, which `ChildCases.handlerKept` supplies after every permitted handler:

* the fatal path of a child group has PID 1's task, in namespace init, as its peer;
* a fatal signal to the namespace-init group is a gap at the root namespace (`fatal_init`), so an
  accepted delivery only drops or ignores it. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM


/-- `child_fatal_step` with the peer from `DeliveryReady`: PID 1's task is in namespace init. -/
theorem child_fatal_ready {s u : KernelState} {pid : ProcessId} {proc : Process}
    (ready : Files.DeliveryReady s.external) (child : pid ≠ .namespaceInit)
    (found : s.external.process? pid = some proc) (status : ExitStatus)
    (events : List Event) (forced : Bool) {es}
    (done : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status events forced = .next u es) :
    u.external = startGroupExitMembers s.external pid proc status (s.external.threadsInOrder pid) ∧
    es = events := by
  have peer : (s.external.threadsInOrder pid).length ≠ s.external.tasks.size := by
    obtain ⟨t, hit, root⟩ := Option.map_eq_some_iff.mp ready.init
    have member : (pid1, t) ∈ s.external.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit
    intro all
    rw [KernelData.threadsInOrder, List.length_mergeSort, ← Std.TreeMap.length_toList] at all
    have eq := List.length_filter_eq_length_iff.mp all (pid1, t) member
    exact child ((beq_iff_eq.mp eq).symm.trans root)
  have base : (if forced then s.external.clearUnkillable pid else s.external) = s.external := by
    simp [KernelData.clearUnkillable, child]
  change (match runOutcome (if forced then s.external.clearUnkillable pid else s.external) [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (events ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = _ at done
  rw [base, fatal_with_peer _ status found peer (by simp [ProcessId.requireNotGlobalInit, child])] at done
  cases done
  exact ⟨rfl, List.append_nil _⟩

/-- A signal taken for default handling: dropped by an unkillable namespace init, or its default
action. -/
theorem delivery_default_branch {s : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    {info : Signal.Info}
    (chosen : (task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task)) = some info)
    (takeSignal : (proc.action info.number).ignores info.number = false)
    (defaulted : (proc.action info.number).handler = Signal.SIG_DFL) (fuel events interrupted growths) :
    let next := {s with external := dequeueSignal s.external tid task info}
    Engine.deliverSignalsUpTo P (fuel+1) s tid events interrupted growths =
      if (next.external.unkillable task.process && !Signal.unblockable info.number) = true then
        Engine.deliverSignalsUpTo P fuel next tid events interrupted growths
      else match Signal.defaultAction info.number with
        | .terminate core => (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) next task.process (.killed info.number core) events false
        | .ignore | .stop => .gap (.feature "a stop signal's default action") := by
  intro next
  rw [Engine.deliverSignalsUpTo]
  simp only [found, chosen, group, takeSignal, defaulted, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rfl

/-- The delivery loop of any task under `DeliveryReady`. -/
theorem deliverUpTo_ready_sig (fuel : Nat) {s u : KernelState} {tid : Tid}
    (ready : Files.DeliveryReady s.external) {events interrupted growths es}
    (edge : Engine.deliverSignalsUpTo P fuel s tid events interrupted growths = .next u es) :
    SigStep tid s.external u.external := by
  induction fuel generalizing s with
  | zero => exact deliverZero_sig edge
  | succ fuel ih =>
    cases found : s.external.task? tid with
    | none =>
      have same : Engine.deliverSignalsUpTo P (fuel+1) s tid events interrupted growths =
          Engine.deliverSignalsUpTo P 0 s tid events interrupted growths := by
        simp [Engine.deliverSignalsUpTo, found]
      rw [same] at edge
      exact deliverZero_sig edge
    | some task =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none => rw [delivery_no_candidate found chosen] at edge; exact deliverZero_sig edge
    | some info =>
    cases group : s.external.process? task.process with
    | none => simp [Engine.deliverSignalsUpTo, found, chosen, group] at edge
    | some proc =>
    let mid : KernelState := {s with external := dequeueSignal s.external tid task info}
    have deq : SigStep tid s.external mid.external := dequeue_sig found info
    have readyMid : Files.DeliveryReady mid.external := (Files.dequeue_signal_frame (info := info) ready found).2
    cases ignored : (proc.action info.number).ignores info.number with
    | true =>
      rw [(delivery_ignored_branch found group chosen ignored fuel events interrupted growths).1] at edge
      exact deq.trans (ih readyMid edge)
    | false =>
      have defaulted : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ group info.number with d | ig
        · exact d
        · simp [Signal.Action.ignores, ig] at ignored
      rw [delivery_default_branch found group chosen ignored defaulted fuel events interrupted growths] at edge
      by_cases dropped : (mid.external.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [if_pos dropped] at edge
        exact deq.trans (ih readyMid edge)
      · rw [if_neg dropped] at edge
        cases action : Signal.defaultAction info.number with
        | ignore | stop => rw [action] at edge; cases edge
        | terminate core =>
          rw [action] at edge
          obtain ⟨t, p, ht, hp, ident, actions, _, _⟩ := dequeue_queue_origin found group info
          by_cases init : task.process = .namespaceInit
          · rw [init] at edge
            exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init)
              readyMid.root edge).elim
          obtain ⟨ue, _⟩ := child_fatal_ready (s := mid) readyMid init hp _ _ _ edge
          obtain ⟨sc, sr⟩ := startGroup_sig (owner := tid) mid.external task.process p (.killed info.number core)
            (mid.external.threadsInOrder task.process) hp (fun m mem => (InitSame.threadsInOrder_mem mem).2)
          rw [ue]
          refine SigStep.ofCore (deq.core.trans sc) (fun rk => sr ?_ (deq.ranged rk))
          cases hg : p.groupExit with
          | some st => exact (deq.ranged rk).group _ p st hp hg
          | none =>
            show Contracts.Attempt.StatusRange (.killed info.number core)
            obtain priv | ⟨g, lookup, sh⟩ := delivery_queue_origin s.external task chosen
            · exact rk.pending tid task found info priv
            · exact rk.shared _ g lookup info sh

/-- `deliverSignals` of any task under `DeliveryReady`. -/
theorem deliverSignals_ready_sig {s u : KernelState} {tid : Tid}
    (ready : Files.DeliveryReady s.external) {events interrupted growths es}
    (edge : Engine.deliverSignals P s tid events interrupted growths = .next u es) :
    SigStep tid s.external u.external := by
  unfold Engine.deliverSignals at edge
  obtain ⟨mid, scan, ret⟩ := onUserReturn_sig (owner := tid) edge
  refine SigStep.trans ?_ ret
  split at scan
  · split at scan
    · exact deliverUpTo_ready_sig _ ready scan
    · have same : mid.external = s.external := KernelFrame.finish_external scan
      rw [same]; exact .refl _ _
  · have same : mid.external = s.external := KernelFrame.finish_external scan
    rw [same]; exact .refl _ _

/-- Completing a syscall under `DeliveryReady` at the handler's kernel. -/
theorem completeSyscall_ready_sig {s u : KernelState} {tid : Tid} {r : Result} {es}
    (ready : Files.DeliveryReady r.kernel)
    (noExec : ∀ e sp, r.outcome ≠ .executes e sp) (noRestore : ∀ c f, r.outcome ≠ .restores c f)
    (completed : Engine.completeSyscall P s tid r = .next u es) :
    SigStep tid r.kernel u.external := by
  cases out : r.outcome with
  | returns v =>
    obtain ⟨call, _, resumed, exitNone, delivery⟩ := completeSyscall_return_delivery out completed
    have hit : r.kernel.task? tid = some call.task := Option.eq_some_of_isSome call.present
    have step1 : SigStep tid r.kernel (r.kernel.setTask tid {call.task with phase := .user}) :=
      SigStep.setOwner hit _ rfl (fun i mem => .inl mem) (fun _ w h => by simp [Task.exitWork] at h)
        (fun h => by rw [exitNone] at h; cases h)
    refine step1.trans (deliverSignals_ready_sig ?_ delivery)
    refine ⟨ready.root, ?_, ready.actions⟩
    change ((r.kernel.setTask tid {call.task with phase := .user}).task? pid1).map _ = _
    rw [LinuxUserProofs.task?_setTask]
    split
    · rename_i eq
      subst eq
      have old := ready.init
      rw [hit] at old
      exact old
    · exact ready.init
  | executes e sp => exact absurd out (noExec e sp)
  | restores c f => exact absurd out (noRestore c f)
  | blocked =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    repeat' (first | contradiction | split at completed)
    all_goals cases completed
    · exact SigStep.of_tables rfl rfl
    · exact (SigStep.modifyTask_view r.kernel tid Rseq.scheduleRefresh (fun _ => rfl)
        (fun _ _ _ h => h)).congr_right rfl rfl
  | exits =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    repeat' (first | contradiction | split at completed)
    cases completed; exact .refl _ _

end ProvableZdr.Gate.Proof.KfSigkill
