import ProvableZdr.Gate.Proof.Files.ExitStages
import ProvableZdr.Gate.Proof.Files.SignalActions

/-! # Kernel actions that keep every socket VSOCK and every disposition default

`Kept k`: every socket of `k` is VSOCK and every process uses default or ignored signal
dispositions. `KeepsAct act`: a successful run of `act` from a kept kernel ends in a kept kernel.
Structure updates that touch neither the socket table nor the process table keep both facts
definitionally (`Kept.same`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls
open Files

namespace SocketKeep

def Kept (k : KernelData) : Prop := OnlyVsockSockets k ∧ defaultActions k

/-- Equal socket and process tables keep both facts. -/
theorem Kept.same {k u : KernelData} (old : Kept k) (sockets : u.sockets = k.sockets)
    (processes : u.processes = k.processes) : Kept u := by
  refine ⟨fun id sock found => old.1 id sock ?_, fun pid p found sig => old.2 pid p ?_ sig⟩
  · simpa only [KernelData.socket?, sockets] using found
  · simpa only [KernelData.process?, processes] using found

theorem Kept.modifyProcess {k : KernelData} (old : Kept k) (id : ProcessId) (f : Process → Process)
    (actions : ∀ p, (f p).signalActions = p.signalActions) : Kept (k.modifyProcess id f) := by
  refine ⟨old.1, fun pid p found sig => ?_⟩
  change (k.processes.modify id f)[pid]? = some p at found
  rw [Std.TreeMap.getElem?_modify] at found
  split at found
  · obtain ⟨q, was, rfl⟩ := Option.map_eq_some_iff.mp found
    simpa only [Process.action, actions] using old.2 id q was sig
  · exact old.2 pid p found sig

/-! ## Process-table updates of the exit path -/

theorem Kept.eraseProcess {k u : KernelData} (old : Kept k) (pid : ProcessId)
    (sockets : u.sockets = k.sockets) (processes : u.processes = k.processes.erase pid) : Kept u := by
  refine ⟨fun id sock found => old.1 id sock ?_, fun key p found sig => old.2 key p ?_ sig⟩
  · simpa only [KernelData.socket?, sockets] using found
  · change u.processes[key]? = some p at found
    rw [processes, Std.TreeMap.getElem?_erase] at found
    split at found
    · contradiction
    · exact found

theorem Kept.reapProcess {k : KernelData} (old : Kept k) (pid : ProcessId) :
    Kept (k.reapProcess pid) :=
  old.eraseProcess pid rfl rfl

theorem Kept.rememberLeader {k : KernelData} (old : Kept k) (pid : ProcessId) :
    Kept (k.rememberLeader pid) := by
  unfold KernelData.rememberLeader
  dsimp only [Id.run, bind, pure]
  split <;> first | exact old | exact old.modifyProcess _ _ (fun _ => rfl)

theorem Kept.retireSignalTarget {k : KernelData} (old : Kept k) (pid : ProcessId) (tid : Tid) :
    Kept (k.retireSignalTarget pid tid) := by
  unfold KernelData.retireSignalTarget
  split
  · exact old
  · exact old.modifyProcess _ _ (fun _ => rfl)

theorem Kept.reparentChildren {k : KernelData} (old : Kept k) (children : List ProcessId)
    (parent : Option Tid) (external : ExternalParent) :
    Kept (k.reparentChildren children parent external) := by
  unfold KernelData.reparentChildren
  induction children generalizing k with
  | nil => exact old
  | cons pid rest ih =>
    simp only [List.foldl_cons]
    exact ih (old.modifyProcess _ _ (fun _ => rfl))

theorem Kept.prepareParentNotification {k u : KernelData} {pid queue} (old : Kept k)
    (prepared : k.prepareParentNotification pid = .ok (u, queue)) : Kept u := by
  unfold KernelData.prepareParentNotification at prepared
  dsimp only [pure, bind, Except.bind] at prepared
  repeat' first
    | contradiction
    | (cases prepared; first | exact old | exact old.reapProcess _ | exact old.eraseProcess pid rfl rfl)
    | split at prepared

theorem Kept.finishProcess {k u : KernelData} {pid status notify events} (old : Kept k)
    (finished : k.finishProcess pid status notify = .ok (u, events)) : Kept u := by
  unfold KernelData.finishProcess at finished
  dsimp only [pure, bind, Except.bind] at finished
  split at finished <;> try contradiction
  rename_i result run
  obtain ⟨v, queue⟩ := result
  have prepared := (old.modifyProcess pid
    (fun p => { p with groupExit := some status, leaderExitStatus := some notify })
    (fun _ => rfl)).prepareParentNotification run
  cases queue <;> cases finished
  · exact prepared
  · exact prepared

theorem Kept.wakeForSignal {k : KernelData} (old : Kept k) (pid : ProcessId) (suggested : Tid)
    (signal : Nat) : Kept (k.wakeForSignal pid suggested signal).1 := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, bind, pure]
  repeat' first
    | exact old
    | exact (old.modifyProcess _ _ (fun _ => rfl))
    | split

set_option maxHeartbeats 2000000 in
theorem Kept.queueParentNotification {k u : KernelData} {pid allocated answers rest} (old : Kept k)
    (queued : k.queueParentNotification pid allocated answers = some (u, rest)) : Kept u := by
  unfold KernelData.queueParentNotification at queued
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at queued
  obtain ⟨child, _, status, _, suggested, _, parentId, _, parent, _, leader, _, eq⟩ := queued
  repeat' first
    | (obtain ⟨rfl, -⟩ := eq
       repeat' first
         | exact old
         | (intro _; rfl)
         | apply Kept.reapProcess
         | apply Kept.modifyProcess
         | apply Kept.wakeForSignal
         | split)
    | split at eq
    | (simp only [Option.bind, Option.some.injEq, Prod.mk.injEq] at eq)

def KeepsAct {α : Type} (act : SysM α) : Prop :=
  ∀ {ctx value next}, Kept ctx.kernel → act.run ctx = .ok (value, next) → Kept next.kernel

namespace KeepsAct

theorem bind {α β} {body : SysM α} {f : α → SysM β} (one : KeepsAct body)
    (two : ∀ a, KeepsAct (f a)) : KeepsAct (body >>= f) := by
  intro ctx value next prior ran
  rw [StateT.run_bind] at ran
  cases got : body.run ctx with
  | error stop => rw [got] at ran; contradiction
  | ok pair =>
    obtain ⟨a, mid⟩ := pair
    rw [got] at ran
    exact two a (one prior got) ran

theorem pure {α} (a : α) : KeepsAct (Pure.pure a : SysM α) := by
  intro ctx value next prior ran; cases ran; exact prior

theorem throw {α} (stop : Stop) : KeepsAct (MonadExceptOf.throw stop : SysM α) := by
  intro ctx value next prior ran; contradiction

theorem get : KeepsAct (MonadStateOf.get : SysM Context) := by
  intro ctx value next prior ran; cases ran; exact prior

theorem readAnswer : KeepsAct Syscalls.readAnswer := by
  rintro ⟨k, answers, es, pages, cpu⟩ _ _ prior ran
  cases answers <;> cases ran <;> exact prior

theorem modify (f : Context → Context) (keep : ∀ ctx, Kept ctx.kernel → Kept (f ctx).kernel) :
    KeepsAct (modify f : SysM Unit) := by
  intro ctx value next prior ran
  cases ran
  exact keep ctx prior

theorem setKernel (k : KernelData) (keep : Kept k) : KeepsAct (Syscalls.setKernel k) := by
  intro ctx value next prior ran
  cases ran
  exact keep

theorem modifyKernel (f : KernelData → KernelData) (keep : ∀ k, Kept k → Kept (f k)) :
    KeepsAct (Syscalls.modifyKernel f) := by
  unfold Syscalls.modifyKernel
  intro ctx value next prior ran
  cases ran
  exact keep _ prior

theorem liftRequire {α} (r : Except MissingFact α) : KeepsAct (Syscalls.liftRequire r : SysM α) := by
  unfold Syscalls.liftRequire
  split
  · exact pure _
  · exact throw _

theorem current : KeepsAct getCurrent := by
  unfold getCurrent
  apply bind get
  intro ctx; split <;> first | exact pure _ | exact throw _

theorem task : KeepsAct getCurrentTask := by
  unfold getCurrentTask
  apply bind get
  intro ctx; split <;> first | exact pure _ | exact throw _

theorem forIn_list {α β} (xs : List α) (init : β) (f : α → β → SysM (ForInStep β))
    (body : ∀ a b, KeepsAct (f a b)) : KeepsAct (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact pure _
  | cons x rest ih =>
    simp only [List.forIn_cons]
    apply bind (body x init)
    intro step
    cases step with
    | done b => exact pure _
    | yield b => exact ih b

end KeepsAct

end SocketKeep

end ProvableZdr.Gate.Proof
