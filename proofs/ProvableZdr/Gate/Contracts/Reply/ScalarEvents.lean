import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.Proof.Files.ClockReturn

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open HandlerEvents

private theorem keepAnswers (n : Nat) : KeepsEvents (readAnswers n) := by
  intro ctx v last ran
  unfold readAnswers at ran
  obtain ⟨c, mid, left, right⟩ := Attempt.run_bind_ok ran
  cases left
  dsimp only at right
  split at right
  · first
      | cases right
      | (obtain ⟨_, _, bad, _⟩ := Attempt.run_bind_ok right; cases bad)
  · first
      | (cases right; rfl)
      | (obtain ⟨_, _, setRun, right⟩ := Attempt.run_bind_ok right
         obtain ⟨_, _, setRun', right⟩ := Attempt.run_bind_ok right
         cases setRun; cases setRun'; cases right; rfl)

private theorem keepMapM {α β : Type} {f : α → SysM β} (body : ∀ a, KeepsEvents (f a)) :
    ∀ xs : List α, KeepsEvents (xs.mapM f)
  | [] => by rw [List.mapM_nil]; exact keepPure _
  | a :: xs => by
    rw [List.mapM_cons]
    exact keepBind (body a) (fun _ => keepBind (keepMapM body xs) (fun _ => keepPure _))

/-- The random bytes are the reply's answers, each checked to be below 256. -/
private theorem keepRandomBytes (n : Nat) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes) n) := by
  rw [Proof.Files.read_random_bytes_eq]
  apply keepBind (keepAnswers n); intro items
  first
    | exact keepMapM (fun answer => by cases answer <;> repeat' handler_event_step) items
    | exact keepBind (keepMapM (fun answer => by cases answer <;> repeat' handler_event_step) items)
        (fun _ => keepPure _)

private theorem keepRandom (args : Getrandom.Arguments) : KeepsEvents (Getrandom.execute args) := by
  unfold Getrandom.execute
  repeat' first
    | apply keepSpace
    | apply keepAccess
    | apply keepShort
    | apply keepRandomBytes
    | apply keepEffect
    | handler_event_step

/-- Short, rejected and successful random-byte copies preserve the syscall event list. -/
theorem getrandom_reply_events {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w)
    (ran : Syscalls.execute s.external 318 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have tasks := (Proof.Files.getrandom_dispatch_processes ran).1
  apply returning_reply_events (body := fun raw => growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw)))
    (fun _ got => inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using got)) rfl _ ran done_
  apply keepGrowing
  apply keepRandom

open LinuxUser.Syscalls.Time

private theorem keepTime (clock) : KeepsEvents (readTime clock) := by
  unfold readTime setTime modifyKernel
  repeat' handler_event_step

private theorem keepClockId (id : Nat) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
  repeat' first
    | (unfold getProcess)
    | (unfold getCurrentTask)
    | (unfold getCurrent)
    | handler_event_step

private theorem keepDiscard {α : Type} {op : SysM α} (keeps : KeepsEvents op) : KeepsEvents (discard op) :=
  show KeepsEvents (op >>= fun _ => pure ()) from keepBind keeps (fun _ => keepPure ())

private theorem keepClock (args : ClockGettime.Arguments) : KeepsEvents (ClockGettime.execute args) := by
  unfold ClockGettime.execute
  repeat' first
    | apply keepDiscard
    | apply keepTime
    | apply keepWrite
    | apply keepClockId
    | (unfold modifyCurrentTask)
    | (unfold modifyKernel)
    | (unfold getProcess)
    | (unfold getCurrentTask)
    | (unfold getCurrent)
    | handler_event_step

/-- Both machine and CPU clocks copy samples without emitting an event, including on a short write. -/
theorem clock_reply_events {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w)
    (ran : Syscalls.execute s.external 228 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have tasks := (Prod.mk.inj (Proof.Files.ClockReturn.dispatch ran).1).1
  apply returning_reply_events (body := fun raw => growingStacks (ClockGettime.execute (ClockGettime.Arguments.decode raw)))
    _ rfl _ ran done_
  · intro t found
    rw [found] at tasks
    obtain ⟨old,lookup,_⟩ := inv.endpoint.pid1Process.task
    rw [lookup] at tasks
    exact (Prod.mk.inj (Option.some.inj tasks)).2.trans (inv.endpoint.pid1Quiet.not_pending lookup)
  · apply keepGrowing
    apply keepClock

end ProvableZdr.Gate.Contracts.Reply
