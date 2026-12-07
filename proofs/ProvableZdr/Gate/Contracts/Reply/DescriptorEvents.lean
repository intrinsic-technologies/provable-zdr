import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.Proof.Files.SocketInstall
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.LinuxLemmas.FileTable

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUser.Syscalls.Socket.Create HandlerEvents

private theorem keepErrnos (errors) : KeepsEvents (readErrorAnswer? errors) := by
  unfold readErrorAnswer?
  repeat' handler_event_step

private theorem keepRequire {α : Type} (recorded : Recorded α) (fact : MissingFact) :
    KeepsEvents (recorded.require fact) := by
  unfold Recorded.require liftRequire
  repeat' handler_event_step

private theorem keepReservation (t limit cap minimum) :
    KeepsEvents (DescriptorReservationChoice.read t limit cap minimum) := by
  unfold DescriptorReservationChoice.read
  repeat' handler_event_step

private theorem keepOrGap (errors uncovered gap) :
    KeepsEvents (readErrorAnswerOrGap? errors uncovered gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft
  repeat' handler_event_step

private theorem keepDiscard {α : Type} {m : SysM α} (h : KeepsEvents m) : KeepsEvents (discard m) := by
  rw [show discard m = (m >>= fun _ => pure ()) from rfl]
  exact keepBind h (fun _ => keepPure _)

/-- `sockCreate` on lean-x86 (AF_VSOCK only); every branch keeps the events. -/
private theorem keepConstructor (a : Arguments) : KeepsEvents (sockCreate a) := by
  unfold sockCreate
  repeat' first | apply keepErrnos | handler_event_step

/-- `Socket.Create.execute` on lean-x86: the socket, the descriptor reservation, the file
allocation answer (`readErrorAnswerOrGap?`) and the install. -/
private theorem keepSocket (a : Arguments) : KeepsEvents (Socket.Create.execute a) := by
  unfold Socket.Create.execute
  repeat' first
    | apply keepConstructor
    | apply keepReservation
    | (apply keepDiscard; apply keepOrGap)
    | apply keepErrnos
    | apply keepRequire
    | (unfold getFileTable)
    | (unfold resourceLimit)
    | (unfold getProcess)
    | (unfold getCurrentTask)
    | (unfold setKernel)
    | (unfold modifyKernel)
    | handler_event_step

/-- Allocating a measured AF_VSOCK descriptor, including any reservation or allocation failure,
produces no stream output. -/
theorem socket_create_reply_events {h s w u es answers} {args : RawArguments} {r : Result}
    (inv : Invariant installed h s w)
    (family : args.arg1 = 40) (type : args.arg2 = 0x80001) (protocol : args.arg3 = 0)
    (ran : Syscalls.execute s.external 41 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have route : catalog.lookup 41 =
      some (Handler.returning (fun raw => Socket.Create.execute (Socket.Create.Arguments.decode raw))) := rfl
  obtain ⟨_,last,_,post,body,_,sweep,final⟩ := Proof.Files.dispatch_return route ran
  have tasks : r.kernel.tasks = s.external.tasks :=
    final ▸ (Proof.Files.driver_tasks sweep).trans (Proof.Files.socket_call_process_tables family type protocol body).1
  apply returning_reply_events (fun _ got => inv.endpoint.pid1Quiet.not_pending
    (by simpa only [KernelData.task?,tasks] using got)) route _ ran done_
  intro ctx v last ok
  exact keepSocket _ ok

private theorem keepPipeCreate (addr flags) : KeepsEvents (Pipe.create addr flags) := by
  unfold Pipe.create
  simp only [List.forIn_cons,List.forIn_nil,pure_bind,bind_assoc]
  repeat' first
    | apply keepWrite
    | apply keepRequire
    | apply keepReservation
    | apply keepDiscard
    | (unfold getFileTable)
    | (unfold resourceLimit)
    | (unfold getCurrentTask)
    | (unfold getProcess)
    | (unfold modifyKernel)
    | handler_event_step

/-- Creating a pipe and copying its two descriptors to the caller emits no packet. -/
theorem pipe_create_reply_events {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w)
    (ran : Syscalls.execute s.external 293 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have view := (SetterFrame.PipeCreate.dispatch ran).1.tasks pid1
  apply returning_reply_events (body := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32)))
    _ rfl _ ran done_
  · intro t found
    obtain ⟨old,lookup,_⟩ := inv.endpoint.pid1Process.task
    have eq : taskSignalView t = taskSignalView old := by simpa [found,lookup] using view
    have pending := congrArg (fun row => row.2.2.2.1 ||
      !(row.2.2.1.filter fun i => !Signal.member row.2.2.2.2 i.number).isEmpty) eq
    exact pending.trans (inv.endpoint.pid1Quiet.not_pending lookup)
  · apply keepGrowing
    apply keepPipeCreate

end ProvableZdr.Gate.Contracts.Reply
