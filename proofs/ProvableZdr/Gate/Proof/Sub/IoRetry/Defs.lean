import ProvableZdr.Gate.Proof.Machine.Extra.IoReply
import ProvableZdr.Gate.Proof.Machine.Defs

/-! # Retried pipe and VSOCK transfers: statement

The frame of the resume step of a task blocked on a transfer wait (pipe read, readv, write,
writev; VSOCK send, receive). The definitions mirror `Machine/Extra/IoRetry.lean`
(`TransferWait`, `RetryPhase`, `IoRetryRows`, `IoRetrySockets`, `IoRetryFrames`) field for field,
so the bridge to that file is structure eta. -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Extra.KernelStop (IoDescriptions)

/-- The waits of a blocked transfer: pipe reads and writes, scalar or vectored, and VSOCK sends
and receives. -/
def TransferWait (wait : Wait) : Prop :=
  (∃ f b n, wait = .pipeRead f b n) ∨ (∃ f bs n, wait = .pipeReadv f bs n) ∨
  (∃ f b n d, wait = .pipeWrite f b n d) ∨ (∃ f bs n d, wait = .pipeWritev f bs n d) ∨
  (∃ it, wait = .socket (.vsock (.send it))) ∨ (∃ it, wait = .socket (.vsock (.receive it)))

/-- How a retried transfer leaves its caller: completed, interrupted with a restart code,
blocked again on its entry, or (a gate child only) exiting on a fatal SIGPIPE. -/
def RetryPhase (tid : Tid) (entry : SyscallEntry) (phase : Task.Phase) : Prop :=
  (∃ v, phase = .parked (entry.complete v)) ∨ (∃ code, phase = .interrupted entry code) ∨
  (∃ w, phase = .blocked entry w) ∨ (tid ≠ pid1 ∧ ∃ work, phase = .exiting work)

/-- Rows of a retried transfer of `tid` (source row `old`, saved `entry`). -/
structure IoRetryRows (k u : KernelData) (tid : Tid) (old : Task) (entry : SyscallEntry) : Prop where
  current : ∀ id, u.current = some id → k.current = some id
  groups : ∀ pid p', u.process? pid = some p' → ∃ p, k.process? pid = some p ∧ p'.sharedPending = p.sharedPending
  exe : ∀ sid, (u.space? sid).bind (·.executable) = (k.space? sid).bind (·.executable)
  others : ∀ id, id ≠ tid → u.task? id = k.task? id
  peers : ∀ sid, sid ≠ old.space → u.space? sid = k.space? sid
  fs : u.fileSystem = k.fileSystem
  ident : u.nextPidIdentity = k.nextPidIdentity
  self : ∃ new, u.task? tid = some new ∧ new.process = old.process ∧ new.space = old.space ∧
    new.robustHead = old.robustHead ∧
    (∀ i ∈ new.pendingSignals, i ∈ old.pendingSignals ∨ i.number = Signal.SIGPIPE) ∧
    (∀ w, new.exitWork = some w → w.childTidStore = none ∧ w.wait = none) ∧
    RetryPhase tid entry new.phase
  sockets : tid ≠ pid1 → ∀ sid, u.socket? sid = k.socket? sid

/-- The socket table of a retried transfer: no socket is added or removed, failed states were
failed before with the same peer and error, and valid socket waits stay valid. -/
structure IoRetrySockets (k u : KernelData) : Prop where
  next : u.sockets.nextSocket = k.sockets.nextSocket
  present : ∀ sid, (u.socket? sid).isSome = (k.socket? sid).isSome
  errors : ∀ sid sock', u.socket? sid = some sock' → ∃ sock, k.socket? sid = some sock ∧
    (∀ p e, sock'.vsockState? = some (.failed p e) → sock.vsockState? = some (.failed p e))
  waits : ∀ w, k.sockets.socketWaitValid k.openFiles k.nextPidIdentity w = true →
    u.sockets.socketWaitValid u.openFiles u.nextPidIdentity w = true

/-- The whole frame of one retried transfer. -/
structure IoRetryFrame (k u : KernelData) (tid : Tid) (old : Task) (entry : SyscallEntry) : Prop where
  rows : IoRetryRows k u tid old entry
  sockets : IoRetrySockets k u
  descriptions : IoDescriptions k u

theorem TransferWait.gate {wait : Wait} (transfer : TransferWait wait) : GateWait wait := by
  rcases transfer with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> trivial

end ProvableZdr.Gate.Proof.Sub.IoRetry
