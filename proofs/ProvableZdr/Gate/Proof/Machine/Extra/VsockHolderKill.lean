import ProvableZdr.Gate.Proof.Machine.Extra.VsockHolderMemory
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectExit
import ProvableZdr.Gate.Proof.Machine.ChildHandlers

namespace ProvableZdr.Gate.Proof.VsockConnect.Kill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk
open Files.WriteActions
variable {base : KernelData}

private abbrev State (base k : KernelData) := Kept base k ∧ Files.DeliveryReady k
local notation "Keeps" => KernelKeeps (State base)

private theorem reads {α : Type} {op : SysM α} (same : Reads op) : Keeps op :=
  fun h ran => same ran ▸ h

private theorem set {k : KernelData} (h : State base k) : Keeps (setKernel k) := by
  rintro _ _ _ _ ⟨⟩
  exact h

private theorem group {k : KernelData} (h : State base k) (pid : ProcessId) (f : Process → Process)
    (same : ∀ p, (f p).signalActions = p.signalActions) : State base (k.modifyProcess pid f) :=
  ⟨h.1,(Handled.modifyProcess k pid f same).ready h.2⟩

private theorem wake {k w : KernelData} (h : State base k) {pid id sig recipient}
    (woke : k.wakeForSignal pid id sig = (w,recipient)) : State base w := by
  refine ⟨?_,(Handled.wake_eq woke).ready h.2⟩
  unfold KernelData.wakeForSignal at woke
  dsimp only [Id.run,pure,bind] at woke
  repeat' split at woke
  all_goals cases woke
  all_goals first | exact h.1 |
    exact h.1.modify _ _ (fun t f row held => h.1 _ _ ⟨t,row,held⟩) |
    exact (h.1.trans (Kept.tables (k := k) (u := k.modifyProcess pid
      (fun p => {p with signalTarget := some _})) rfl)).modify _ _ (fun t f row held => h.1 _ _ ⟨t,row,held⟩)

private theorem discard (pid : ProcessId) (sig : Nat) : Keeps (SendSignal.discardInitStop pid sig) := by
  intro c l out h ran
  refine ⟨?_,(Handlers.discardStop pid sig ran).ready h.2⟩
  unfold SendSignal.discardInitStop at ran
  split at ran
  · cases ran; exact h.1
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  split at ran
  · cases ran; exact h.1
  obtain ⟨_,_,applied,tail⟩ := run_bind_ok ran
  cases tail; cases applied
  rintro id file ⟨t,row,held⟩
  change (c.kernel.tasks.map _)[id]? = some t at row
  rw [Std.TreeMap.getElem?_map] at row
  obtain ⟨old,was,rfl⟩ := Option.map_eq_some_iff.mp row
  exact h.1 _ _ ⟨old,was,by split at held <;> exact held⟩

private theorem action (p sig) : Reads (SendSignal.action p sig) := by
  unfold SendSignal.action; repeat' reads_step

private theorem ignored (k pid blocked act sig) : Reads (SendSignal.ignored k pid blocked act sig) := by
  unfold SendSignal.ignored; repeat' first | with_reducible apply Reads.require | reads_step

private theorem queue (t id p uid sig code) : Reads (SendSignal.queueEntry t id p uid sig code) := by
  -- lean-x86: the queue allocation answer is `SendSignal.QueueAllocation.read`.
  unfold SendSignal.queueEntry SendSignal.QueueAllocation.read
  repeat' first | with_reducible apply Reads.succeeds | reads_step

private theorem wakeQueue {k : KernelData} (h : State base k) (pid : ProcessId) (tid : Tid)
    (sig : Nat) (pending : List Signal.Info) :
    Keeps (setKernel ((k.wakeForSignal pid tid sig).1.modifyProcess pid (fun p => {p with sharedPending := pending}))) :=
  set (group (wake (pid := pid) (id := tid) (sig := sig) h rfl) pid
    (fun p => {p with sharedPending := pending}) (fun _ => rfl))

private theorem killCaller (pid : ProcessId) (sig : Nat) : Keeps (SendSignal.killCaller pid sig) :=
  fun h ran => ⟨h.1.trans (Kept.fatal_handler h.2 ran),(Handled.fatal h.2 ran).1.ready h.2⟩

private theorem getWith {α : Type} {op : Context → SysM α}
    (body : ∀ c, State base c.kernel → Keeps (op c)) : Keeps (get >>= op) :=
  fun {c _ _} h ran => body c h h (Transfers.run_get_bind ran)

local macro "kill_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

set_option maxHeartbeats 2400000 in
/-- Waking a signal recipient preserves its held wait. A fatal signal moves
each member's own held wait into that member's exit work. -/
theorem handler {k : KernelData} {raw answers cpu r} (ready : Files.DeliveryReady k)
    (ran : Syscalls.execute k 62 raw answers cpu = .ok r) : Kept k r.kernel := by
  apply Kept.dispatchHandler (handler := Syscalls.Kill.execute) rfl _ ran
  intro last out body
  have initial : State k k := ⟨.refl _,ready⟩
  suffices walk : KernelKeeps (State k) _ from (walk initial body).1
  -- lean-x86: kill's external-PID answer is read by `Kill.ExternalChoice.read?`.
  have ext (sig known capable) : KernelKeeps (State k) (Kill.ExternalChoice.read? sig known capable) := by
    unfold Kill.ExternalChoice.read?
    repeat' first
      | with_reducible exact KernelKeeps.peek
      | (with_reducible apply KernelKeeps.discarded; exact KernelKeeps.answer)
      | kill_walk
  unfold Syscalls.Kill.execute
  repeat' first
    | with_reducible apply ext
    | with_reducible apply wakeQueue (by assumption)
    | (change KernelKeeps _ (modifyKernel _); rintro _ _ _ h ⟨⟩; exact group h _ _ (fun _ => rfl))
    | with_reducible apply killCaller
    | with_reducible apply discard
    | with_reducible apply reads (action ..)
    | with_reducible apply reads (ignored ..)
    | with_reducible apply reads (queue ..)
    | with_reducible refine getWith (fun _ _ => ?_)
    | kill_walk

end ProvableZdr.Gate.Proof.VsockConnect.Kill
