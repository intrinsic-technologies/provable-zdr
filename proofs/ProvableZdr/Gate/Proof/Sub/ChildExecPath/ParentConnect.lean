import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentVsock

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket KernelFrame

namespace ParentAction
variable {S : KernelData → Prop}

theorem description (fd : BitVec 32) : ParentAction S (LinuxUser.Syscalls.Files.openDescription? fd) := by
  have context (k t d) : ParentAction S (LinuxUser.Syscalls.Files.descriptorContext? k t d) := by
    unfold LinuxUser.Syscalls.Files.descriptorContext?
    repeat' first | with_reducible apply ret | split
  unfold LinuxUser.Syscalls.Files.openDescription?
  repeat' first | with_reducible apply table | with_reducible apply context | parent_packet

end ParentAction

namespace ParentState
variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

private theorem socket_case {α : Type} (file : OpenFile)
    (f : Except Errno (SocketId × LinuxUser.Socket) → SysM α) (bad : ∀ e, Acts (f (.error e)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → Acts (f (.ok (id,sock)))) :
    Acts (socketFromFile file >>= f) := by
  -- `socketFromFile` (lean-x86) tests `testSocket` and reads the socket table.
  have noGrew : ∀ {c : Context} {i a n r},
      (socketFromFile file).run c ≠ .error (.input (.grewStack i a n r)) := by
    intro c i a n r ran
    unfold socketFromFile at ran
    split at ran
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
      split at ran <;> cases ran
    · cases ran
    · cases ran
  have tail : ∀ {c : Context} {v mid}, ParentState base c.kernel →
      (socketFromFile file).run c = .ok (v, mid) → ParentState base mid.kernel ∧ Acts (f v) := by
    intro c v mid held ran
    obtain ⟨same, found⟩ := Extra.KernelStop.ConnectOps.socket_run ran
    refine ⟨by rw [same]; exact held, ?_⟩
    cases v with
    | error e => exact bad e
    | ok pair =>
      obtain ⟨id, sock⟩ := pair
      obtain ⟨st, kind⟩ := held.sockets id sock (found id sock rfl).2
      exact good id sock st kind
  constructor
  · intro c last out held ran
    obtain ⟨v, mid, lookup, rest⟩ := run_bind_ok ran
    obtain ⟨held', acts⟩ := tail held lookup
    exact acts.ok held' rest
  · intro c id start n rem held fail
    rcases KWalk.run_bind_error fail with first | ⟨v, mid, lookup, rest⟩
    · exact (noGrew first).elim
    obtain ⟨held', acts⟩ := tail held lookup
    exact acts.grew held' rest

theorem connect (args : Connect.Arguments) : Acts (Connect.execute args) := by
  unfold Connect.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible apply socketConnect
    | with_reducible apply ParentAction.ret
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | with_reducible refine socket_case _ _ (fun _ => ?_) (fun _ _ _ kind => ?_)
    | with_reducible apply ParentAction.description
    | with_reducible apply read
    | with_reducible apply ParentAction.outcomeErrors
    | with_reducible apply ParentAction.branch
    | with_reducible refine ParentAction.bind ?_ (fun _ => ?_)
    | split

end ParentState

theorem parent_connect_handler {s : KernelState} {answers r} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 42)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentMemory s.external r.kernel := by
  rw [nr] at ran
  have start := ParentState.start mi pk (pendingSyscall_lookup call).1
  suffices post : ParentState s.external r.kernel from post.memory
  apply Walk.dispatch_noKvm (fun x : ParentState s.external _ => x.free)
    (handler := fun a => growingStacks (Connect.execute (.decode a))) rfl _ ran
  exact fun body => (ParentState.connect _).retries (fun h upper => h.grow upper) start body

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
