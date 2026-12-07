import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentWait
import ProvableZdr.Gate.Proof.Machine.ProcessClock

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

namespace ParentState
variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

theorem time (clock : Clock) : Acts (Time.readTime clock) := by
  have observe (state : TimeState) : Acts (setTime state) := ParentAction.changed _ (fun _ h => h.tables)
  unfold Time.readTime
  repeat' first | with_reducible apply observe | parent_packet

theorem clock (args : Time.ClockGettime.Arguments) : Acts (Time.ClockGettime.execute args) := by
  have choose (id : Nat) : Acts
      ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
    repeat' first | with_reducible apply ParentAction.task | with_reducible apply ParentAction.process |
      with_reducible apply ParentAction.curr | parent_packet
  have account (pid : ProcessId) (f : Process → Process) (same : ∀ p, (f p).signalActions = p.signalActions) :
      Acts (modifyKernel (fun k => k.modifyProcess pid f)) := by
    apply ParentAction.changed
    intro k h
    exact h.tables (ready := ⟨h.ready.root,h.ready.init,(privconst% ProvableZdr.Gate.Proof.Files.SignalActions
      ProvableZdr.Gate.Proof.Files.change_actions) h.ready.actions pid f same⟩)
  have sample (v : Option Nat) : Acts (modifyCurrentTask (fun t => {t with processCpuSample := v})) :=
    ParentAction.changeTask _ (fun h found => h.setTask found _)
  have forget {α β : Type} (v : β) {op : SysM α} (saved : Acts op) : Acts (Functor.mapConst v op) :=
    ParentAction.bind saved (fun _ => ParentAction.ret v)
  have reading (c : Clock) : Acts (Time.ClockGettime.Choice.read c) := by
    unfold Time.ClockGettime.Choice.read readLeadingError? peekError? peekAnswer? discard
    repeat' first | with_reducible apply forget | with_reducible apply time | parent_packet
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply choose
    | with_reducible apply reading
    | with_reducible apply write
    | with_reducible apply time
    | with_reducible apply sample
    | (with_reducible apply account; exact fun _ => rfl)
    | with_reducible apply ParentAction.task
    | with_reducible apply ParentAction.process
    | parent_packet

theorem sleep (args : Time.Nanosleep.Arguments) : Acts (Time.Nanosleep.execute args) := by
  have timer (id : Int) (absolute : Bool) : Acts ((privconst% LinuxUser.Syscalls.Time.Nanosleep
      LinuxUser.Syscalls.Time.Nanosleep.timerClock) id absolute) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
    repeat' parent_packet
  have stamp (addr) : Acts (readUserTimeSpec addr) := by
    unfold readUserTimeSpec
    repeat' first | with_reducible apply read | parent_packet
  have deadline (clk ticks) : Acts (Time.deadlineIn clk ticks) := by
    unfold Time.deadlineIn
    repeat' first | with_reducible apply time | parent_packet
  have reset : Acts (modifyCurrentTask (fun t => {t with restartBlock := none})) :=
    ParentAction.changeTask _ (fun h found => h.setTask found _)
  unfold Time.Nanosleep.execute
  repeat' first | with_reducible apply timer | with_reducible apply stamp | with_reducible apply deadline |
    with_reducible apply reset | with_reducible apply block | with_reducible apply ParentAction.task | parent_packet

theorem sleep_retry (w : Sleep) : Acts (Time.Nanosleep.resume w) := by
  have forget {α β : Type} (v : β) {op : SysM α} (saved : Acts op) : Acts (Functor.mapConst v op) :=
    ParentAction.bind saved (fun _ => ParentAction.ret v)
  unfold Time.Nanosleep.resume Time.readExpiry Time.readAtOrAfter discard
  repeat' first | with_reducible apply forget | with_reducible apply time | parent_packet

theorem sleep_interrupt (w : Sleep) : Acts (Time.Nanosleep.interrupt w) := by
  unfold Time.Nanosleep.interrupt
  repeat' first | with_reducible apply time | with_reducible apply write | parent_packet

end ParentState

theorem parent_time_handler {s : KernelState} {answers r} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 228 ∨ Engine.syscallNumber call.entry.context = 230)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentMemory s.external r.kernel := by
  have start := ParentState.start mi pk (pendingSyscall_lookup call).1
  suffices post : ParentState s.external r.kernel from post.memory
  rcases nr with clock | sleep
  · rw [clock] at ran
    apply Walk.returning_noKvm start (fun x => x.free)
      (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl _ ran
    exact (ParentState.clock _).retries (fun h upper => h.grow upper)
  · rw [sleep] at ran
    apply Walk.dispatch_noKvm (fun x : ParentState s.external _ => x.free)
      (handler := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl _ ran
    exact fun body => (ParentState.sleep _).retries (fun h upper => h.grow upper) start body

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
