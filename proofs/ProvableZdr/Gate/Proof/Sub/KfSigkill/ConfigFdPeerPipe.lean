import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdVsock
import ProvableZdr.Gate.Proof.Machine.VsockSendProtocols
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead
import ProvableZdr.Gate.Proof.Files.WriteActionHandler

/-! The pipe transfer walk from `Fields.Pid1.ResumeFacts`, projected onto a connected
socket row. Copying to userspace, waking pollers and changing pipe offsets preserve
the row. A broken pipe may also deliver SIGPIPE to the caller. -/
namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.PeerIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Procs
open Files.WriteActions (KernelKeeps)
open LinuxUser.Syscalls.Socket

abbrev Rows (id : SocketId) (peer : LinuxUser.Socket.VsockAddress) (k : KernelData) :=
  ReadParts.PeerAt k id peer ∧ Files.DeliveryReady k ∧ OnlyVsockSockets k

abbrev Action (id : SocketId) (peer : LinuxUser.Socket.VsockAddress) {α : Type} (op : SysM α) :=
  KernelKeeps (Rows id peer) op

variable {watched : SocketId} {remote : LinuxUser.Socket.VsockAddress}
local notation "State" => Rows watched remote
local notation "Keeps" => Action watched remote

theorem memory {k u : KernelData} (old : State k) (frame : MemoryFrame k u) : State u := by
  cases frame
  exact ⟨old.1, ⟨old.2.1.root, old.2.1.init, old.2.1.actions⟩, old.2.2⟩

theorem block (w : Wait) : Keeps (Syscalls.block w) := by
  intro c l v old ran
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  have rdy := (Walk.blocking w ran).ready old.2.1
  rw [eq] at rdy ⊢
  exact ⟨old.1, rdy, old.2.2⟩

theorem signal (tid : Tid) (t : Task) : Keeps (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER) := by
  intro c l v old ran
  have peer := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdVsock
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.VsockTransfer.signal) tid t ⟨old.2.1,old.1⟩ ran
  have families := (privconst% ProvableZdr.Gate.Proof.Machine.VsockSendProtocols
    ProvableZdr.Gate.Proof.Resume.ReadyProtocols.signal) tid t old.2.1 old.2.2 ran
  exact ⟨peer.2, peer.1, families.2⟩

theorem read {α : Type} {op : SysM α} (onlyReads : Reads op) : Keeps op :=
  fun h ran => onlyReads ran ▸ h

theorem listLoop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x b, Keeps (f x b)) : Keeps (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem rangeLoop {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i b, Keeps (f i b)) : Keeps (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact listLoop _ _ _ each

macro "peer_io_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Files.WriteActions.KernelKeeps.getState
  | with_reducible exact Files.WriteActions.KernelKeeps.answer
  | with_reducible exact Files.WriteActions.KernelKeeps.task
  | with_reducible exact read Reads.space
  | with_reducible apply Files.WriteActions.KernelKeeps.succeeds
  | with_reducible apply read (Reads.errors _)
  | with_reducible apply Files.WriteActions.KernelKeeps.access
  | with_reducible apply block
  | with_reducible apply signal
  | with_reducible exact KernelKeeps.current
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine listLoop _ _ _ (fun _ _ => ?_)
  | with_reducible refine rangeLoop _ _ _ (fun _ _ => ?_)
  | split)

macro "peer_unfold_io " name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore name.getId.eraseMacroScopes.getPrefix name.getId.eraseMacroScopes)))

/-- One copy-out (`writeUserBytesEnd`, lean-x86), complete or faulted part way. -/
private theorem ended (a : BitVec 64) (bs : List UInt8) (n : Nat) (full : Bool) :
    Keeps (writeUserBytesEnd a bs n full) := by
  intro c last value h ran
  exact memory h (MemoryFrame.writeEnd ran)

/-- The scatter copies the first `count` bytes (lean-x86), each buffer with
`writeUserBytesEnd`. -/
theorem scatter (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | peer_io_walk

/-- The read pass's reply count, its bound, and the discarded copy (lean-x86). -/
private theorem replyCount : Keeps readCount := by
  unfold readCount
  repeat' peer_io_walk

private theorem drop {α : Type} {op : SysM α} (kept : Keeps op) : Keeps (discard op) :=
  Files.WriteActions.KernelKeeps.discarded kept

private theorem chosen (available count : Nat) : Keeps (Pipe.ReadChoice.ofCount available count) := by
  unfold Pipe.ReadChoice.ofCount
  repeat' peer_io_walk

/-- The write pass's failure choice (lean-x86): the reply's chunk and errno, read ahead. -/
private theorem writeChoice (chunks : Nat) : Keeps (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read peekAnswers
  repeat' first | with_reducible apply drop | peer_io_walk

theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' peer_io_walk

theorem getPipe (fd : OpenFileId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) fd) := by
  peer_unfold_io LinuxUser.Syscalls.Pipe.getPipe
  repeat' peer_io_walk

theorem pipeOf (id : PipeId) : Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  peer_unfold_io LinuxUser.Syscalls.Pipe.pipeOf
  repeat' peer_io_walk

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) :
    Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩
  exact ⟨h.1, ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩,h.2.2⟩

theorem notifyReaders (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩
  exact ⟨h.1, ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩,h.2.2⟩

theorem notifyWriters (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩
  exact ⟨h.1, ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩,h.2.2⟩

theorem notifyWrite (id : PipeId) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  peer_unfold_io LinuxUser.Syscalls.Pipe.notifyAfterWrite
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | peer_io_walk

theorem readPass (f opened id bs n first) : Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id bs n first) := by
  peer_unfold_io LinuxUser.Syscalls.Pipe.readPass
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible exact replyCount
    | with_reducible apply drop
    | with_reducible apply chosen
    | with_reducible apply scatter
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | peer_io_walk

set_option maxHeartbeats 1800000 in
theorem writePass (f opened id bs n written first) :
    Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) f opened id bs n written first) := by
  have discardAnswer : Keeps (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ old ran
    cases answers <;> cases ran; exact old
  peer_unfold_io LinuxUser.Syscalls.Pipe.writePass
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWrite
    | with_reducible apply writeChoice
    | with_reducible exact discardAnswer
    | with_reducible apply readBuffers
    | peer_io_walk

theorem pipeRead (fd : OpenFileId) (bs : List UserBuffer) (n : Nat) : Keeps (Pipe.resumeRead fd bs n) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply getPipe | with_reducible apply readPass | peer_io_walk

theorem pipeWrite (fd : OpenFileId) (bs : List UserBuffer) (n written : Nat) :
    Keeps (Pipe.resumeWrite fd bs n written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | peer_io_walk


end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.PeerIO
