import ProvableZdr.Llama2c.Game.Cuts
import ProvableZdr.Llama2c.Pipe.Capacity
import LinuxUserProofs.VM.Quiet
import LinuxUserProofs.VM.KvmRelease

namespace ProvableZdr.Llama2c.Composition

open LinuxUser LinuxUserProofs.VM LinuxUserPrelude ProvableZdr.Spec ProvableZdr.Spec.Llama2c
open LinuxUser.Syscalls.Files

/-- Identity of the open description selected by this task's descriptor table. -/
def descriptionId? (s : KernelState) (tid : Tid) (fd : DescriptorNumber) : Option OpenFileId := do
  let task ← s.external.task? tid
  let table ← s.external.fileTable? task.fileTable
  return (← table.descriptors.get? fd).openFileId

/-- The standard descriptors retain their launch targets and access modes across row boundaries.
    The sink can accept charged output even after many short flushes. -/
structure PipeFrame (l : Launch) (s : KernelState) : Prop where
  stdin : descriptorFile? s l.tid 0 = some (pipeFile l.ports.source 0)
  stdout : descriptorFile? s l.tid 1 = some (pipeFile l.ports.sink 1)
  stderr : descriptorFile? s l.tid 2 = some (pipeFile l.ports.sink 1)
  identities : ∀ fd ∈ ([0,1,2] : List DescriptorNumber), descriptionId? s l.tid fd = descriptionId? l.initial l.tid fd
  source : ∃ q, s.external.pipe? l.ports.source = some q
  closed : s.external.pipeHasWriter l.ports.source = false
  sink : ∃ q, s.external.pipe? l.ports.sink = some q ∧ Llama2c.Pipe.Packed q
  reader : s.external.pipeHasReader l.ports.sink = true

/-- musl's pending byte count at a completed stdio operation (Stdio.pending). -/
def filePending (s : KernelState) (file : BitVec 64) : Nat :=
  (X86Proofs.memLoad s.external (file+40) 64).toNat -
    (X86Proofs.memLoad s.external (file+56) 64).toNat

def stdoutPending (s : KernelState) : Nat := filePending s 0x417220
def stderrPending (s : KernelState) : Nat := filePending s 0x417020

def CutCharge (l : Launch) (s : KernelState) : Prop :=
  (pipeBytes s l.ports.sink).length + stdoutPending s + stderrPending s ≤ Llama2c.outMax

abbrev pipeNumber (e : SyscallEntry) := (e.context.get .rax &&& 0xffffffff).toNat
abbrev pipeArgs (e : SyscallEntry) := LinuxUser.Engine.syscallArguments e.context

/-- Every output attempt goes through the admission, including an attempt with a bad fd.
    Reads of the model and tokenizer files stay in the reader's own rows. -/
def PipeCall (e : SyscallEntry) : Prop :=
  ((pipeNumber e = SYS_read ∨ pipeNumber e = SYS_readv) ∧ (pipeArgs e).arg1 = 0) ∨
    pipeNumber e = SYS_write ∨ pipeNumber e = SYS_writev

def PendingPipe (l : Launch) (s : KernelState) (e : SyscallEntry) : Prop :=
  s.external.current = some l.tid ∧
    (∃ t, s.external.task? l.tid = some t ∧ t.phase = .syscall e) ∧ PipeCall e

/-- Decode each 16-byte entry of the actual user array, then use the model's clamped iterator. -/
def PipeVector (s : KernelState) (sp : AddressSpace) (e : SyscallEntry) (buffers : List UserBuffer) : Prop :=
  ∃ raw : List UserBuffer, raw.length = (pipeArgs e).arg3.toNat ∧
    (raw ≠ [] → AddressSpace.isUserRange (pipeArgs e).arg2.toNat (16 * raw.length) = true) ∧
    (∀ i (h : i < raw.length), ∃ bytes,
      sp.readBytes s.external.backing ((pipeArgs e).arg2.toNat + 16*i) 16 = some bytes ∧
      decodeIovec bytes = raw[i]) ∧
    importIovecs raw = .ok ⟨buffers, (buffers.map (·.length)).sum⟩

def scalarBuffers (e : SyscallEntry) : List UserBuffer :=
  [⟨(pipeArgs e).arg2.toNat, min (pipeArgs e).arg3.toNat maxRwCount⟩]

inductive PipeShape (s : KernelState) (sp : AddressSpace) (e : SyscallEntry) : Bool → List UserBuffer → Prop where
  | read (nr : pipeNumber e = SYS_read) (fd : (pipeArgs e).arg1 = 0) : PipeShape s sp e false (scalarBuffers e)
  | readv {bs} (nr : pipeNumber e = SYS_readv) (fd : (pipeArgs e).arg1 = 0) (arity : (pipeArgs e).arg3 = 2)
      (vec : PipeVector s sp e bs) : PipeShape s sp e false bs
  | write (nr : pipeNumber e = SYS_write) (fd : (pipeArgs e).arg1 = 1 ∨ (pipeArgs e).arg1 = 2) :
      PipeShape s sp e true (scalarBuffers e)
  | writev {bs} (nr : pipeNumber e = SYS_writev) (fd : (pipeArgs e).arg1 = 1 ∨ (pipeArgs e).arg1 = 2)
      (arity : (pipeArgs e).arg3.toNat ≤ 2) (vec : PipeVector s sp e bs) : PipeShape s sp e true bs

/-- The active flush charges its remaining kernel request and the other FILE's pending bytes.
    A retry uses the advanced iovecs even if the active FILE's wpos has not yet been reset. -/
structure WriteCharge (l : Launch) (s : KernelState) (e : SyscallEntry) (request : Nat) where
  pending : Nat
  fresh : Nat
  demand : pending + fresh = request
  bound : (pipeBytes s l.ports.sink).length +
    (if (pipeArgs e).arg1 = 1 then stderrPending s else stdoutPending s) + pending + fresh ≤ Llama2c.outMax

/-- Form the charge from a real FILE at flush entry. The prefix already published by
    this flush is included once, even when musl still holds the original wpos. -/
def WriteCharge.ofFlush {l : Launch} {s : KernelState} {e : SyscallEntry} {request : Nat}
    (base : KernelState) (fresh sent : Nat)
    (growth : (pipeBytes s l.ports.sink).length = (pipeBytes base l.ports.sink).length + sent)
    (other : (if (pipeArgs e).arg1 = 1 then stderrPending s else stdoutPending s) =
      (if (pipeArgs e).arg1 = 1 then stderrPending base else stdoutPending base))
    (remaining : sent + request ≤ (if (pipeArgs e).arg1 = 1 then stdoutPending base else stderrPending base) + fresh)
    (reserve : (pipeBytes base l.ports.sink).length + stdoutPending base + stderrPending base + fresh ≤ Llama2c.outMax) :
    WriteCharge l s e request := by
  let buffered := min request ((if (pipeArgs e).arg1 = 1 then stdoutPending base else stderrPending base) - sent)
  have fits : buffered ≤ request := Nat.min_le_left ..
  refine ⟨buffered, request - buffered, by omega, ?_⟩
  rw [other, growth]
  by_cases stdout : (pipeArgs e).arg1 = 1 <;> simp only [stdout, ite_true, ite_false] at remaining ⊢ <;> omega

/-- A read copies at most the available source bytes. In particular EOF and zero-length
    segments impose no buffer access premise. -/
def PipeAccess (s : KernelState) (sp : AddressSpace) (access : AddressSpace.Access) :
    List UserBuffer → Nat → Prop
  | [], _ => True
  | b :: rest, left =>
    let n := min b.length left
    (n ≠ 0 → AddressSpace.isUserRange b.address n = true ∧ sp.accessiblePrefix s.external.backing access b.address n = n) ∧
      PipeAccess s sp access rest (left - n)

/-- Site owners obtain the shape and accessible ranges from the saved registers, FILE and stack.
    The write charge is for this particular imported vector or scalar count. -/
structure PipeRequest (l : Launch) (s : KernelState) (e : SyscallEntry) where
  space : AddressSpace
  selected : s.external.currentSpace? = some space
  writing : Bool
  buffers : List UserBuffer
  shape : PipeShape s space e writing buffers
  access : PipeAccess s space (if writing then .read else .write) buffers
    (if writing then (buffers.map (·.length)).sum else (pipeBytes s l.ports.source).length)
  short : writing = true → (buffers.map (·.length)).sum ≤ 4096
  charge : writing = true → Nonempty (WriteCharge l s e (buffers.map (·.length)).sum)

def PipeRequest.bytes {l s e} (r : PipeRequest l s e) : List UInt8 :=
  r.buffers.flatMap fun b => (r.space.readPrefix s.external.backing .read b.address b.length).bytes

/-- Device effects refer to the completed syscall for this same answer list. Negative errno
    and EOF move zero bytes. Successful writes publish a prefix of the gathered bytes. -/
structure PipeReturned {l s e} (r : PipeRequest l s e) (answers : List Syscalls.Answer)
    (t : KernelState) : Prop where
  frame : PipeFrame l t
  user : t.external.current = some l.tid ∧ ∃ task, t.external.task? l.tid = some task ∧ task.phase = .user
  completions : NoHiddenCompletions t
  ttys : ∀ tty, ttyWritten l.initial t tty = []
  completed : ∃ c value, Ladder.completedSyscall P s answers = some c ∧ c.result = some value ∧
    c.number = pipeNumber e ∧ c.arguments = pipeArgs e ∧ CallOk l.tid s c ∧
    value.toNat ≤ (r.buffers.map (·.length)).sum ∧
    (if r.writing then
      value.toNat ≤ r.bytes.length ∧
      pipeBytes t l.ports.sink = pipeBytes s l.ports.sink ++ r.bytes.take value.toNat ∧
      pipeBytes t l.ports.source = pipeBytes s l.ports.source
    else pipeBytes t l.ports.sink = pipeBytes s l.ports.sink ∧
      pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop value.toNat)

/-- Each admitted request has a productive reply. Every answer rejects or returns visibly. -/
structure PipeTurn {l s e} (r : PipeRequest l s e) : Prop where
  enabled : ∃ answers t, LinuxUser.Engine.step P s (.reply answers) = .next t []
  reply : ∀ answers, LinuxUser.Engine.step P s (.reply answers) = .reject ∨
    ∃ t, LinuxUser.Engine.step P s (.reply answers) = .next t [] ∧ PipeReturned r answers t

theorem PipeTurn.accepted {l s e r} (turn : @PipeTurn l s e r) {answers t events}
    (next : LinuxUser.Engine.step P s (.reply answers) = .next t events) :
    events = [] ∧ PipeReturned r answers t := by
  rcases turn.reply answers with reject | ⟨_, go, returned⟩
  · rw [reject] at next
    cases next
  rw [go] at next
  cases next
  exact ⟨rfl, returned⟩

theorem PipeTurn.advance {l s e r} (turn : @PipeTurn l s e r) : Advance s := by
  obtain ⟨answers, t, next⟩ := turn.enabled
  exact ⟨[.reply answers], .inr ⟨by simp [Ladder.trace, next, Ladder.exitStatus?], by simp [Ladder.productive]⟩⟩

/-- Transfer only the bytes actually published, retaining the rest of this charge for a retry.
    The other stream's existing reservation survives the transfer. -/
theorem PipeReturned.writeBalance {l s e r answers t} (h : @PipeReturned l s e r answers t)
    (write : r.writing = true) (credit : WriteCharge l s e (r.buffers.map (·.length)).sum) :
    ∃ c v, Ladder.completedSyscall P s answers = some c ∧ c.result = some v ∧
      (pipeBytes t l.ports.sink).length = (pipeBytes s l.ports.sink).length + v.toNat ∧
      (pipeBytes t l.ports.sink).length + (if (pipeArgs e).arg1 = 1 then stderrPending s else stdoutPending s) +
        (credit.pending + credit.fresh - v.toNat) ≤ Llama2c.outMax := by
  obtain ⟨c, v, hc, hv, _, _, _, size, transfer⟩ := h.completed
  simp only [write, ite_true] at transfer
  have len : (pipeBytes t l.ports.sink).length = (pipeBytes s l.ports.sink).length + v.toNat := by
    rw [transfer.2.1, List.length_append, List.length_take, Nat.min_eq_left transfer.1]
  exact ⟨c, v, hc, hv, len, by have := credit.demand; have := credit.bound; omega⟩

theorem PipeReturned.bounded {l s e r answers t} (h : @PipeReturned l s e r answers t)
    (before : (pipeBytes s l.ports.sink).length ≤ Llama2c.outMax) :
    (pipeBytes t l.ports.sink).length ≤ Llama2c.outMax := by
  cases write : r.writing with
  | true =>
    obtain ⟨credit⟩ := r.charge write
    obtain ⟨_, _, _, _, _, bound⟩ := h.writeBalance write credit
    omega
  | false =>
    obtain ⟨_, _, _, _, _, _, _, _, transfer⟩ := h.completed
    simp only [write, Bool.false_eq_true, ite_false] at transfer
    simpa [transfer.1] using before

/--  quiet-task condition together with absence of KVM at a pipe copy. -/
def PipeQuiet (s : KernelState) : Prop := Quiet s.external ∧ NoKvm s.external

structure PipeDevice (l : Launch) : Prop where
  transfer : ∀ {s e}, PendingPipe l s e → PipeFrame l s → Safe l.initial s l.tid l.ports →
    PipeQuiet s → ∀ r : PipeRequest l s e, PipeTurn r

/-- Evidence kept at an intermediate row state. The quantified entry fixes the actual pending
    kernel request. A pure instruction row may exclude such an entry. -/
structure PipeRow (l : Launch) (s : KernelState) : Prop where
  frame : PipeFrame l s
  pending : ∀ e, PendingPipe l s e → ∃ r : PipeRequest l s e, PipeTurn r

def PipeReplyAt (l : Launch) (s : KernelState) : Decision → Prop
  | .reply _ => ∃ e, PendingPipe l s e
  | _ => False

/-- The concrete transfer available to the caller when proving its invariant at the successor. -/
def PipeEffects (l : Launch) (s : KernelState) (d : Decision) (t : KernelState) : Prop :=
  match d with
  | .reply answers => ∀ e, PendingPipe l s e → ∃ r : PipeRequest l s e, PipeReturned r answers t
  | _ => True

theorem PipeRow.effects {l s d t events} (row : PipeRow l s)
    (next : LinuxUser.Engine.step P s d = .next t events) : PipeEffects l s d t := by
  cases d <;> try trivial
  rename_i answers
  intro e pending
  obtain ⟨r, turn⟩ := row.pending e pending
  exact ⟨r, (turn.accepted next).2⟩

theorem PipeRow.ofDevice {l s} (device : PipeDevice l) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : PipeQuiet s)
    (site : ∀ e, PendingPipe l s e → Nonempty (PipeRequest l s e)) : PipeRow l s := by
  refine ⟨frame, fun e h => ?_⟩
  obtain ⟨r⟩ := site e h
  exact ⟨r, device.transfer h frame safe quiet r⟩

theorem PipeRow.ofUser {l s} (frame : PipeFrame l s) (user : ∃ t, s.external.task? l.tid = some t ∧ t.phase = .user) :
    PipeRow l s := by
  refine ⟨frame, fun e ⟨_, ⟨t, h, pending⟩, _⟩ => ?_⟩
  obtain ⟨u, hu, phase⟩ := user
  have eq := Option.some.inj (h.symm.trans hu)
  subst u
  rw [phase] at pending
  cases pending

end ProvableZdr.Llama2c.Composition
