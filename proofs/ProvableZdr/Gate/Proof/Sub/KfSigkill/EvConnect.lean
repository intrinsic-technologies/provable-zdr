import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvWalk
import ProvableZdr.Gate.Contracts.Reply.ConnectEvents

/-! # `connect` (42) emits socket outputs only

Copy of the main proof's `connectHeld` / `connectBody` (`Contracts/Reply/ConnectEvents.lean`) with
`NoExits` in place of `NoStreams`, under `OnlyVsockSockets` (`mi.sockets`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open LinuxUser.Syscalls.Socket
open Contracts.Reply.HandlerEvents

/-- `op` appends no exit, starting in a kernel satisfying `site`. -/
def EvAt (site : KernelData → Prop) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx v last}, site ctx.kernel → op.run ctx = .ok (v,last) → NoExits ctx.events → NoExits last.events

namespace EvAt

theorem ofSafe {α site} {op : SysM α} (safe : EvSafe op) : EvAt site op := fun _ ran old => safe ran old

theorem bind {α β : Type} {site} {op : SysM α} {f : α → SysM β}
    (first : EvAt site op)
    (retain : ∀ {ctx v mid}, site ctx.kernel → op.run ctx = .ok (v,mid) → site mid.kernel)
    (next : ∀ x, EvAt site (f x)) : EvAt site (op >>= f) := by
  intro ctx v last siteAt ran old
  obtain ⟨x,mid,firstRun,rest⟩ := run_bind_ok ran
  exact next x (retain siteAt firstRun) rest (first siteAt firstRun old)

end EvAt

/-- Socket output step (`Network.emit`). -/
theorem EvSafe.inetEmit (id : SocketId) (out : Socket.NetworkOutput) : EvSafe (Network.emit id out) := by
  unfold Network.emit
  apply EvSafe.append
  intro _ _ mem
  simp at mem

private theorem connectHeld (file id sock state bytes nonblock) :
    EvSafe (Vsock.connect file id sock state bytes nonblock) := by
  have state (id st) : KeepsEvents
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.setState))))
    repeat' keep_walk
  have err (es us gap) : KeepsEvents (readErrorAnswerOrGap? es us gap) := by
    unfold readErrorAnswerOrGap? noAnswerLeft; repeat' keep_walk
  have await (file) : KeepsEvents
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.awaitConnection) file) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
    unfold block getSyscallEntry modifyCurrentTask modifyKernel getCurrentTask getCurrent
    repeat' keep_walk
  unfold Vsock.connect
  repeat' (try simp only [pure_bind,Bool.false_eq_true,ite_false,ite_true]) <;> first
    | with_reducible apply EvSafe.inetEmit
    | (with_reducible apply EvSafe.keeps; apply state)
    | (with_reducible apply EvSafe.keeps; apply err)
    | (with_reducible apply EvSafe.keeps; apply await)
    | ev_step

private theorem socketBranch {α : Type} (file : OpenFile) {f : Except Errno (SocketId × LinuxUser.Socket) → SysM α}
    (bad : ∀ err, EvAt OnlyVsockSockets (f (.error err)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → EvAt OnlyVsockSockets (f (.ok (id,sock)))) :
    EvAt OnlyVsockSockets (socketFromFile file >>= f) := by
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

private theorem connectBody (args) : EvAt OnlyVsockSockets (Connect.execute args) := by
  have descriptor (fd) : KeepsEvents (LinuxUser.Syscalls.Files.openDescription? fd) := by
    unfold LinuxUser.Syscalls.Files.openDescription?
    repeat' keep_walk
  have bytes (addr n) : KeepsEvents (readUserBytes addr n) := by
    repeat' keep_walk
  have err (es) : KeepsEvents (readErrorAnswer? es) := by repeat' keep_walk
  have pre {α β : Type} {a : SysM α} {f : α → SysM β} (keep : KeepsEvents a)
      (next : ∀ v, EvAt OnlyVsockSockets (f v)) : EvAt OnlyVsockSockets (a >>= f) :=
    EvAt.bind (EvAt.ofSafe (EvSafe.keeps keep)) (fun h r => Proof.Files.PreservesProtocols.any a h r) next
  have held (fd id sock st bytes nb) : EvAt OnlyVsockSockets (Vsock.connect fd id sock st bytes nb) :=
    EvAt.ofSafe (connectHeld _ _ _ _ _ _)
  unfold Connect.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind,Bool.false_eq_true,ite_false,ite_true]) <;> first
    | with_reducible apply held
    | (apply EvAt.ofSafe; first | apply EvSafe.ret | apply EvSafe.stop)
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | refine socketBranch _ (fun _ => ?_) (fun _ _ _ _ => ?_)
    | with_reducible refine pre (descriptor _) (fun _ => ?_)
    | with_reducible refine pre (bytes _ _) (fun _ => ?_)
    | with_reducible refine pre (err _) (fun _ => ?_)
    | split

theorem connect_ev {k : KernelData} {raw answers cpu r} (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) : NoExits r.events := by
  obtain ⟨last, run, events⟩ := Cleanup.OpenEvents.dispatch_outcome_events
    (body := fun raw => growingStacks (Connect.execute (Connect.Arguments.decode raw))) rfl ran
  rw [events]
  refine EvSafe.growingAt OnlyVsockSockets ?_ (fun h r old => connectBody _ h r old) sockets run NoExits.nil
  intro k id addr n perms kind prior
  unfold StackGrowth.grow
  split <;> exact prior

end ProvableZdr.Gate.Proof.KfSigkill
