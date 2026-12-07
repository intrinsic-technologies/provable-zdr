import ProvableZdr.Gate.Proof.Machine.Extra.WaitFormation

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket Extra.KernelStop

private abbrev ConnectWait (w : Wait) := ∃ f, w = .socket (.vsock (.connect f))

private theorem vsock_connect (file id sock state bytes nb) :
    WaitInstalled ConnectWait (Vsock.connect file id sock state bytes nb) := by
  unfold Vsock.connect
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' (try dsimp only) <;> (try simp only [pure_bind,Bool.false_eq_true,ite_false,ite_true]) <;> first
    | with_reducible exact WaitInstalled.block _ ⟨_,rfl⟩
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.throws _)
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split

private def ConnectBody (op : SysM Outcome) :=
  ∀ {ctx last : Context}, OnlyVsockSockets ctx.kernel → op.run ctx = .ok (.blocked,last) →
    ∃ tid t e w, last.kernel.current = some tid ∧ last.kernel.task? tid = some t ∧
      t.phase = .blocked e w ∧ ConnectWait w

private theorem before {α} {op : SysM α} {f : α → SysM Outcome} (protocol : Files.PreservesProtocols op)
    (tail : ∀ x, ConnectBody (f x)) : ConnectBody (op >>= f) := by
  intro ctx last old ran
  obtain ⟨v,mid,read,rest⟩ := run_bind_ok ran
  exact tail v (protocol old read) rest

private theorem socket_case (file : OpenFile) {f : Except Errno (SocketId × LinuxUser.Socket) → SysM Outcome}
    (bad : ∀ err, ConnectBody (f (.error err)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → ConnectBody (f (.ok (id,sock)))) :
    ConnectBody (socketFromFile file >>= f) := by
  intro ctx last prior ran
  rw [StateT.run_bind] at ran
  unfold socketFromFile at ran
  cases target : file.target <;>
    simp only [target,OpenTarget.testSocket,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at ran <;>
    first | contradiction | exact bad _ prior ran | skip
  split at ran
  · rename_i sock lookup
    obtain ⟨st,kind⟩ := prior _ sock lookup
    exact good _ sock st kind prior ran
  · contradiction

private theorem body (args : Connect.Arguments) : ConnectBody (Connect.execute args) := by
  have ret (v : BitVec 64) : ConnectBody (pure (.returns v)) := by intro _ _ _ h; cases h
  have stop (err : Stop) : ConnectBody (throw err) := by intro _ _ _ h; cases h
  have desc := (privconst% ProvableZdr.Gate.Proof.Files.Connect ProvableZdr.Gate.Proof.Files.open_description)
  have opt (c : Prop) [Decidable c] (addr n) :
      Files.PreservesProtocols (if c then pure (some []) else readUserBytes addr n) := by
    split <;> first | exact Files.PreservesProtocols.pure _ | exact Files.read_bytes _ _
  have reach (file id sock state bytes nb) : ConnectBody (Vsock.connect file id sock state bytes nb) := fun _ ran => vsock_connect file id sock state bytes nb ran
  unfold Connect.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind,Bool.false_eq_true,ite_false,ite_true]) <;> first
    | with_reducible exact reach ..
    | with_reducible exact ret _
    | with_reducible exact stop _
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | with_reducible refine socket_case _ (fun _ => ?_) (fun _ _ _ kind => ?_)
    | with_reducible refine before (desc _) (fun _ => ?_)
    | with_reducible refine before (Files.read_bytes _ _) (fun _ => ?_)
    | with_reducible refine before (opt _ _ _) (fun _ => ?_)
    | with_reducible refine before (Files.PreservesProtocols.readError _) (fun _ => ?_)
    | split

theorem connect_parks {k : KernelData} {raw answers cpu r} (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) (blocked : r.outcome = .blocked) :
    ∃ tid t e w, r.kernel.current = some tid ∧ r.kernel.task? tid = some t ∧ t.phase = .blocked e w ∧
      ∃ f, w = .socket (.vsock (.connect f)) := by
  obtain ⟨ctx,last,⟨_,net⟩,run,out⟩ := blocked_catalog_body_at
    (op := fun raw => Connect.execute (Connect.Arguments.decode raw)) OnlyVsockSockets sockets
    (fun k id start n pm kind old => by unfold StackGrowth.grow; split <;> exact old) rfl ran blocked
  rw [out]
  exact body _ net run

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
