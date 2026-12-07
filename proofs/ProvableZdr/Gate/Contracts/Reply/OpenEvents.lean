import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.Proof.Files.OpenTables

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open HandlerEvents

private theorem keepPath (addr : Nat) : KeepsEvents (checkUserString addr pathMax) := by
  unfold checkUserString checkUserAccessFor
  repeat' first
    | apply keepStack
    | handler_event_step

private theorem keepOpen (req : Open.Request) : KeepsEvents req.execute := by
  unfold Open.Request.execute
  apply keepBind keepGet
  intro ctx
  apply keepBind (fun ran => congrArg Context.events (Proof.Files.open_resources_of_ok ran).1)
  intro rs
  have choose : KeepsEvents (Open.Choice.read ctx.kernel rs req >>= fun c =>
      applyEffect (Open.effect ctx.kernel rs req c)) := by
    apply keepBind (fun ran => Cleanup.OpenEvents.choice_events ran)
    intro c first v last ran
    cases ran
    rfl
  dsimp only
  split
  · intro start v last run
    obtain ⟨⟨⟩, mid, path, rest⟩ := Attempt.run_bind_ok run
    exact (choose rest).trans (keepPath req.pathAddress path)
  · intro start v last run
    exact choose run

/-- A scalar open reply produces no events, including when copying its path retries after
stack growth. -/
theorem open_reply_events {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w) (ran : Syscalls.execute s.external 2 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have tasks := (Proof.Files.open_dispatch_tables ran).1
  apply returning_reply_events (body := fun raw => growingStacks (Open.execute (Open.Arguments.decode raw)))
    (fun _ got => inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using got)) rfl _ ran done_
  apply keepGrowing
  apply keepOpen

end ProvableZdr.Gate.Contracts.Reply
