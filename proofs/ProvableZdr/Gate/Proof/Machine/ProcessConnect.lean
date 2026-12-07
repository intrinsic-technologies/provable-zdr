import ProvableZdr.Gate.Proof.Machine.ProcessReleaseFile

namespace ProvableZdr.Gate.Proof.Procs.ConnectCall
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket Walk

private theorem before {S : KernelData → Prop} {Q : Outcome → KernelData → Prop} {α : Type} {a : SysM α} {f : α → SysM Outcome}
    (keep : Files.WriteActions.KernelKeeps S a) (tail : ∀ x, Execs.Outcomes S Q (f x)) : Execs.Outcomes S Q (a >>= f) := by
  intro ctx last out h ran
  obtain ⟨v, mid, first, rest⟩ := run_bind_ok ran
  exact tail v (keep h first) rest

private theorem setState (child : Option Tid) (id st) : StateAction child
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  rintro ctx _ _ h ⟨⟩
  exact h.withIO (sockets := _)

private theorem emit (id out) : Reads (Socket.Network.emit id out) := by rintro _ _ _ ⟨⟩; rfl

private theorem orGap (errors uncovered gap) : Reads (readErrorAnswerOrGap? errors uncovered gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft
  repeat' reads_step

section
variable {S : KernelData → Prop} {Q : Outcome → KernelData → Prop}
variable (returned : ∀ v {k}, S k → Q (.returns v) k)
variable (set : ∀ id st, Files.WriteActions.KernelKeeps S
  ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st))
variable (park : ∀ file, Execs.Outcomes S Q (block (.socket (.vsock (.connect file)))))

include returned set park in
set_option maxHeartbeats 1500000 in
private theorem vsock (fd id sock st bytes nonblocking) :
    Execs.Outcomes S Q (Vsock.connect fd id sock st bytes nonblocking) := by
  unfold Vsock.connect
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' (try dsimp only) <;> (try simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind]) <;> first
    | with_reducible apply Execs.Outcomes.ret (fun _ h => returned _ h)
    | with_reducible apply Execs.Outcomes.stop
    | with_reducible apply Execs.Outcomes.stop_bind
    | with_reducible exact park _
    | with_reducible refine before (set _ _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (emit _ _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (orGap _ _ _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (Reads.errors _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind Reads.getState (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind Reads.task (fun _ => ?_)
    | split

private abbrev SocketBody (S : KernelData → Prop) :=
  Execs.Outcomes (fun k => S k ∧ OnlyVsockSockets k) Q

private theorem socketCase (file : OpenFile)
    {f : Except Errno (SocketId × LinuxUser.Socket) → SysM Outcome}
    (bad : ∀ err, SocketBody (Q := Q) S (f (.error err)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → SocketBody (Q := Q) S (f (.ok (id, sock)))) :
    SocketBody (Q := Q) S (socketFromFile file >>= f) := by
  have reads : Reads (socketFromFile file) := by
    unfold socketFromFile
    repeat' reads_step
  intro ctx last out held ran
  obtain ⟨r, mid, first, rest⟩ := run_bind_ok ran
  have kept : S mid.kernel ∧ OnlyVsockSockets mid.kernel := by rw [reads first]; exact held
  rcases r with err | ⟨id, sock⟩
  · exact bad err kept rest
  · cases kind : sock.protocolState with
    | vsock st => exact good id sock st kind kept rest

private theorem description (fd) : Reads (LinuxUser.Syscalls.Files.openDescription? fd) := by
  unfold LinuxUser.Syscalls.Files.openDescription?
  repeat' first | with_reducible exact Reads.table | with_reducible apply Reads.descriptor | reads_step

private theorem optionalBytes (c : Prop) [Decidable c] (addr n) :
    Reads (if c then pure (some []) else readUserBytes addr n) := by
  split <;> first | exact Reads.ret _ | exact Reads.readBytes _ _

include returned set park in
set_option maxHeartbeats 1900000 in
theorem body_preserves (args : Connect.Arguments) : SocketBody (Q := Q) S (Connect.execute args) := by
  have supported (fd id sock st bytes nonblocking) : SocketBody (Q := Q) S (Vsock.connect fd id sock st bytes nonblocking) :=
    fun h ran => vsock returned set park fd id sock st bytes nonblocking h.1 ran
  unfold Connect.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact supported ..
    | with_reducible apply Execs.Outcomes.ret (fun _ h => returned _ h.1)
    | with_reducible apply Execs.Outcomes.stop
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | with_reducible refine socketCase _ (fun _ => ?_) (fun _ _ _ kind => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (description _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (Reads.readBytes _ _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (optionalBytes _ _ _) (fun _ => ?_)
    | with_reducible refine Execs.Outcomes.reads_bind (Reads.errors _) (fun _ => ?_)
    | split

end

/-- A connect reply uses the VSOCK protocol for every live descriptor that resolves to a
socket. Connecting can update the socket, return an error or park the calling task. -/
theorem completed {s u : KernelState} {child tid raw answers r es}
    (mi : MachineInv s) (old : Facts s.external child)
    (ran : Syscalls.execute s.external 42 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply HandlerResult.complete _ done_
  apply Handles.dispatchAt (handler := fun a => growingStacks (Connect.execute (.decode a))) rfl _ ran
  intro out mid ranBody
  refine Walk.retry_exit (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩)
    (body := Connect.execute (.decode raw)) (P := fun k => HandlerState child k ∧ OnlyVsockSockets k)
    (Q := HandlerResult child) ?_ (body_preserves (fun v {_} h => HandlerResult.returned v h) (setState child)
      (fun file => Handles.blocking (.socket (.vsock (.connect file))) trivial (fun _ _ => rfl)) _) ⟨.of_machine mi old, mi.sockets⟩ ranBody
  intro k id addr n perm kind h
  refine ⟨h.1.grow .., ?_⟩
  unfold StackGrowth.grow
  split <;> exact h.2

end ProvableZdr.Gate.Proof.Procs.ConnectCall
