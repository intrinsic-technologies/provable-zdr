import ProvableZdr.Gate.Contracts.Reply.ReleaseEvents
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket HandlerEvents

private theorem connectPacket (id peer) :
    PreservesNoStreams (fun _ => True) (Network.emit id (.vsockConnect peer)) := by
  intro ctx v last _ ran old
  cases ran
  apply old.append
  intro other bytes
  simp

private theorem connectHeld (file id sock state bytes nonblock) :
    PreservesNoStreams (fun _ => True) (Vsock.connect file id sock state bytes nonblock) := by
  have state (id st) : KeepsEvents
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.setState))))
    unfold modifyKernel
    repeat' handler_event_step
  have err (es us gap) : KeepsEvents (readErrorAnswerOrGap? es us gap) := by
    unfold readErrorAnswerOrGap? noAnswerLeft; repeat' handler_event_step
  have blocking (w) : KeepsEvents (block w) := by
    unfold block getSyscallEntry modifyCurrentTask modifyKernel getCurrentTask getCurrent
    repeat' handler_event_step
  have task : KeepsEvents getCurrentTask := by unfold getCurrentTask; repeat' handler_event_step
  have await (file) : KeepsEvents
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.awaitConnection) file) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
    unfold block getSyscallEntry modifyCurrentTask modifyKernel getCurrentTask getCurrent
    repeat' handler_event_step
  have branch {α : Type} (p : Prop) [Decidable p] (a b : SysM α)
      (left : PreservesNoStreams (fun _ => True) a) (right : PreservesNoStreams (fun _ => True) b) :
      PreservesNoStreams (fun _ => True) (if p then a else b) := by split <;> assumption
  have stop {α β : Type} (e : Stop) (f : α → SysM β) :
      PreservesNoStreams (fun _ => True) (throw e >>= f) := by rintro _ _ _ _ ⟨⟩
  have seq {α β : Type} {a : SysM α} {f : α → SysM β} (x : PreservesNoStreams (fun _ => True) a)
      (y : ∀ v, PreservesNoStreams (fun _ => True) (f v)) : PreservesNoStreams (fun _ => True) (a >>= f) :=
    PreservesNoStreams.bind x (fun _ _ => trivial) y
  unfold Vsock.connect
  repeat' (try simp only [pure_bind,Bool.false_eq_true,ite_false,ite_true]) <;> first
    | apply branch
    | apply stop
    | apply connectPacket
    | (apply PreservesNoStreams.quiet; first | apply state | apply err | apply await | apply blocking | apply keepPure | apply keepThrow | apply keepGet | exact task)
    | (refine seq ?_ (fun _ => ?_))
    | (dsimp only)
    | split

private theorem socketBranch {α : Type} (file : OpenFile) {f : Except Errno (SocketId × LinuxUser.Socket) → SysM α}
    (bad : ∀ err, PreservesNoStreams OnlyVsockSockets (f (.error err)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → PreservesNoStreams OnlyVsockSockets (f (.ok (id,sock)))) :
    PreservesNoStreams OnlyVsockSockets (socketFromFile file >>= f) := by
  intro ctx value last prior ran old
  rw [StateT.run_bind] at ran
  unfold socketFromFile at ran
  cases target : file.target.testSocket <;>
    simp only [target,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at ran <;>
    first | contradiction | exact bad _ prior ran old | skip
  split at ran
  · rename_i sock lookup
    obtain ⟨st,kind⟩ := prior _ sock lookup
    exact good _ sock st kind prior ran old
  · contradiction

private theorem connectBody (args) : PreservesNoStreams OnlyVsockSockets (Connect.execute args) := by
  have descriptor (fd) : KeepsEvents (LinuxUser.Syscalls.Files.openDescription? fd) := by
    unfold LinuxUser.Syscalls.Files.openDescription? LinuxUser.Syscalls.Files.descriptorContext? getFileTable
    repeat' handler_event_step
  have bytes (addr n) : KeepsEvents (readUserBytes addr n) := by
    unfold readUserBytes readSucceedsOr
    repeat' first | apply keepAccess | apply keepSpace | handler_event_step
  have err (es) : KeepsEvents (readErrorAnswer? es) := by unfold readErrorAnswer?; repeat' handler_event_step
  have pre {α β : Type} {a : SysM α} {f : α → SysM β} (keep : KeepsEvents a)
      (next : ∀ v, PreservesNoStreams OnlyVsockSockets (f v)) :
      PreservesNoStreams OnlyVsockSockets (a >>= f) :=
    PreservesNoStreams.bind (PreservesNoStreams.quiet keep)
      (fun h r => Proof.Files.PreservesProtocols.any a h r) next
  have held (fd id sock st bytes nb) : PreservesNoStreams OnlyVsockSockets (Vsock.connect fd id sock st bytes nb) := by
    intro ctx v last _ ran old
    exact connectHeld _ _ _ _ _ _ trivial ran old
  unfold Connect.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind,Bool.false_eq_true,ite_false,ite_true]) <;> first
    | with_reducible apply held
    | (apply PreservesNoStreams.quiet; first | apply keepPure | apply keepThrow)
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | refine socketBranch _ (fun _ => ?_) (fun _ _ _ _ => ?_)
    | with_reducible refine pre (descriptor _) (fun _ => ?_)
    | with_reducible refine pre (bytes _ _) (fun _ => ?_)
    | with_reducible refine pre (err _) (fun _ => ?_)
    | split

theorem connect_reply_no_stream {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w) (sockets : OnlyVsockSockets s.external)
    (ran : Syscalls.execute s.external 42 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : NoStreams es := by
  have route : catalog.lookup 42 = some (fun raw => growingStacks (Connect.execute (Connect.Arguments.decode raw))) := rfl
  obtain ⟨last,body,events⟩ := Cleanup.OpenEvents.dispatch_outcome_events route ran
  have raw : NoStreams r.events := by
    rw [events]
    apply PreservesNoStreams.growing _ (connectBody _) sockets body .nil
    intro k id addr n perms kind prior
    unfold StackGrowth.grow
    split <;> exact prior
  obtain ⟨_,out⟩ | out :=
    (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.outcome_catalog) route
      ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.outcomes_growing)
       ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.connect_results) _)) ran
  · obtain ⟨_,found,_⟩ := inv.endpoint.pid1Process.task
    have off := (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.off_of_signal_view) found
      (inv.endpoint.pid1Quiet.not_pending found) ((SetterFrame.VsockCall.dispatch sockets ran).tasks pid1)
    exact quiet_return_events out off done_ ▸ raw
  · exact (completeSyscall_blocked out done_).2.1 ▸ raw

end ProvableZdr.Gate.Contracts.Reply
