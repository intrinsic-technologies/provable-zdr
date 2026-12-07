import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectIssue
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectReply
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectOtherRetry
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Machine.Extra.VsockHolderOrdinary
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryExec
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryTransfer
import ProvableZdr.Gate.Proof.Machine.Extra.VsockHolderKill
import ProvableZdr.Gate.Proof.Machine.Extra.VsockHolderGroupExit

namespace ProvableZdr.Gate.Proof.VsockConnect
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem Kept.start {s u : KernelState} {ctx : Machine.ThreadContext} {k : KernelData} {tid ev es}
    (mi : MachineInv s) (rows : k.tasks = s.external.tasks) (ready : Files.DeliveryReady k)
    (ran : Engine.deliverSignals P {ctx.installUser s with
      external := k.modifyTask tid fun t => {t with phase := .user}} tid ev = .next u es) :
    Kept s.external u.external := by
  let awake := fun t : Task => {t with phase := Task.Phase.user}
  let next := k.modifyTask tid awake
  have live : Files.DeliveryReady next := by
    refine ⟨ready.root,?_,ready.actions⟩
    unfold next
    rw [task?_modifyTask]
    split
    · subst tid
      simpa only [Option.map_map,Function.comp_def,awake] using ready.init
    · exact ready.init
  have inactive (task : Task) (hit : next.task? tid = some task) : task.rseq = none := by
    unfold next at hit
    rw [task?_modifyTask,ite_eq_left rfl] at hit
    obtain ⟨old,row,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact mi.childCalls.rseq tid old (by simpa only [KernelData.task?,rows] using row)
  have frame : Kept s.external next :=
    (Kept.tables rows).modify tid awake (fun _ _ _ held => by cases held)
  exact frame.trans (Kept.delivery live inactive ran)

private theorem Kept.device {k u : KernelData} {nr raw} (sockets : OnlyVsockSockets k)
    (dev : KernelFrame.Device nr raw k u) (number : nr.toNat ∈ [33,41,293]) : Kept k u := by
  obtain ⟨before,after_,growth,body,rest⟩ := dev
  apply (Kept.tables growth.quiet.tasks).trans
  apply Kept.trans _ (Kept.tables rest.tasks)
  cases body with
  | dup result =>
    rcases result with rfl | ⟨_,_,_,_,_,_,rfl | ⟨file,es,release⟩⟩
    · exact .refl _
    · exact Kept.tables rfl
    · have net : OnlyVsockSockets before := growth.induct_state sockets (by
        intro v id start n reg _ held; unfold StackGrowth.grow; split <;> exact held)
      have q := Quiet.releaseChecked (k := _) (run := release) (by exact net)
      exact (Kept.tables rfl).trans (Kept.tables q.tasks)
  | socket result =>
    rcases result with unchanged | ⟨mid,caller,fd,file,table,steady,_,rfl⟩
    · exact Kept.tables unchanged.tasks
    · exact Kept.tables steady.tasks
  | pipe result =>
    rcases result with unchanged | ⟨mid,caller,fd1,fd2,f1,f2,pipes,quiet,_,rfl⟩
    · exact Kept.tables unchanged.tasks
    · exact Kept.tables quiet.tasks
  | arch => exact (by decide : (158 : BitVec 64).toNat ∉ [33,41,293]) number |>.elim

private theorem transfers_or_exec {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20,59])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Kept s.external r.kernel := by
  have split : ∀ n ∈ [0,1,19,20,59], n ∈ [0,1,19,20] ∨ n = 59 := by decide
  rcases split _ member with io | exec
  · exact (Extra.KernelStop.Wait4Handler.TransferRows.transfer_frame mi call io ran).2
  · exact (Extra.KernelStop.Wait4Handler.ExecImage.dispatch_frame mi call (BitVec.eq_of_toNat_eq exec) ran).2

theorem unique_step {s u : KernelState} {d es}
    (mi : MachineInv s) (old : VsockConnectHolderUnique s.external)
    (step : Engine.step P s d = .next u es) : VsockConnectHolderUnique u.external := by
  cases d with
  | run i => exact old.of_kept (Kept.run mi step)
  | schedule tid => exact old.of_kept (Kept.schedule mi step)
  | network id evt => exact old.of_kept (Kept.network step)
  | trigger | externalPipeEnd | reapExternal => exact (KernelFrame.accepted mi step).elim
  | resume tid ans => exact old.of_kept (Kept.resume mi step)
  | reply ans =>
    cases KernelFrame.reply mi step with
    | exit r cur row phase raw done_ => exact old.of_kept (Kept.exitReply mi cur row phase raw done_)
    | start cur row phase ran done_ _ _ handled tables =>
      exact old.of_kept (Kept.start mi tables
        (handled.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)) done_)
    | syscall call r pending raw done_ _ _ ready noRestore _ _ fork openRows _ devices =>
      apply VsockConnectHolderUnique.of_kept _ (Kept.completion ready (KernelFrame.handler_unregistered mi call raw) noRestore done_)
      let nr := Engine.syscallNumber call.entry.context
      by_cases mem : nr.toNat ∈ KernelFrame.descriptorMemoryCalls
      · exact old.of_kept (Kept.memoryHandlers mi call mem raw)
      by_cases ordinary : nr.toNat ∈ [3,8,9,61]
      · exact old.of_kept (Kept.ordinaryHandlers mi call ordinary raw)
      by_cases arch : nr = 158
      · exact old.of_kept (Kept.archOrSleep mi call (.inl arch) raw)
      by_cases sleep : nr = 230
      · exact old.of_kept (Kept.archOrSleep mi call (.inr sleep) raw)
      by_cases kill : nr = 62
      · change Engine.syscallNumber call.entry.context = 62 at kill
        exact old.of_kept (Kill.handler (.of_process mi.pid1.pid1Process mi.defaultActions) (kill ▸ raw))
      by_cases exiting : nr = 231
      · change Engine.syscallNumber call.entry.context = 231 at exiting
        exact old.of_kept (GroupExit.handler mi call exiting (exiting ▸ raw))
      by_cases member : nr.toNat ∈ [2,33,41,42,57,293]
      case neg =>
        have partition : ∀ n ∈ childReplyNumbers, n ∈ [2,33,41,42,57,293] ∨
            n ∈ KernelFrame.descriptorMemoryCalls ∨ n ∈ [3,8,9,61] ∨ n ∈ [158,230] ∨
            n ∈ [62,231] ∨ n ∈ [0,1,19,20,59] := by decide
        have pair := (((partition nr.toNat (KernelFrame.pending_census mi call)).resolve_left member).resolve_left mem).resolve_left ordinary
        apply old.of_kept (transfers_or_exec mi call _ raw)
        apply (pair.resolve_left ?_).resolve_left
        · simp only [List.mem_cons,List.not_mem_nil,or_false]
          exact fun h => h.elim (fun n => kill (BitVec.eq_of_toNat_eq n)) (fun n => exiting (BitVec.eq_of_toNat_eq n))
        · simp only [List.mem_cons,List.not_mem_nil,or_false]
          exact fun h => h.elim (fun n => arch (BitVec.eq_of_toNat_eq n)) (fun n => sleep (BitVec.eq_of_toNat_eq n))
      by_cases device : nr.toNat ∈ [33,41,293]
      · have dev : nr.toNat ∈ fieldReplyNumbers :=
          (by decide : ∀ n ∈ [33,41,293], n ∈ fieldReplyNumbers) _ device
        exact old.of_kept (Kept.device mi.sockets (devices dev) device)
      have rest : nr.toNat ∈ [2,42,57] :=
        (by decide : ∀ n ∈ [2,33,41,42,57,293], n ∈ [33,41,293] ∨ n ∈ [2,42,57]) _ member |>.resolve_left device
      rcases List.mem_cons.mp rest with op | rem
      · exact old.of_kept (Kept.tables (openRows (BitVec.eq_of_toNat_eq op)).1)
      rcases List.mem_cons.mp rem with con | rem
      · have n : Engine.syscallNumber call.entry.context = 42 := BitVec.eq_of_toNat_eq con
        exact dispatched_connect old mi.sockets (n ▸ raw)
      have n : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq (List.mem_singleton.mp rem)
      exact old.of_kept (Kept.forkHandler (fork n))

/-- Induction over the machine edges, using machine facts only at their source. -/
theorem unique_reached {h s} (steps : Reached installed h s)
    (machine : ∀ edge ∈ h, MachineInv edge.before) : VsockConnectHolderUnique s.external := by
  induction steps with
  | boot _ loaded => exact .boot loaded
  | snoc prior step ih =>
    apply unique_step (machine _ (List.mem_append_right _ List.mem_cons_self)) _ step
    exact ih (fun edge mem => machine edge (List.mem_append_left _ mem))

end ProvableZdr.Gate.Proof.VsockConnect
