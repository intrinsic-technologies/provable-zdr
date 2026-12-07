import ProvableZdr.Llama2c.Musl.Stdio.Physical
import ProvableZdr.Spec.Llama2c.TtyLaunch

namespace ProvableZdr.Llama2c.Musl.Stdio

open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs

inductive InputPhase where
  | system (consumed : Nat) | user (consumed : Nat) | marker | eof
  deriving DecidableEq

/-- Partial kernel reads may split a line before its terminating LF. The tail after
VEOF is fixed at launch and is left completely arbitrary. -/
def InputPhase.queue (sys user : List UInt8) (tail : List Tty.Input) : InputPhase → List Tty.Input
  | .system n => (Spec.lineEntries (sys ++ [10])).drop n ++
      Spec.lineEntries (user ++ [10]) ++ [.endOfFile] ++ tail
  | .user n => (Spec.lineEntries (user ++ [10])).drop n ++ [.endOfFile] ++ tail
  | .marker => .endOfFile :: tail
  | .eof => tail

def InputPhase.valid (sys user : List UInt8) : InputPhase → Prop
  | .system n => n ≤ sys.length | .user n => n ≤ user.length | _ => True

def pending (k : KernelData) (p : Ptr) : Nat := (field k p 40 64).toNat - (field k p 56 64).toNat

structure Session where
  initial : KernelState
  pty : TtyId
  ckpt : FileId
  tok : FileId
  systemLine : List UInt8
  userLine : List UInt8
  tail : List Tty.Input

def written (s : Session) (k : KernelData) : Nat :=
  let before := ((s.initial.external.tty? s.pty).map (·.output.length)).getD 0
  (((k.tty? s.pty).map (·.output)).getD []).length - before

/-- Stable-state predicate for the stdio component of L2Inv. The list and phase are
ghost arguments so callers can relate entry and return, including preserving EOF.
Use local in-progress representations between a callback and its FILE-field stores. -/
structure StdioInv (s : Session) (owns : KernelData → Ptr → Nat → Prop)
    (files : List OpenFileSlot) (phase : InputPhase) (k : KernelData) : Prop where
  staticIn : FileRep k stdin .stdin
  staticOut : FileRep k stdout .stdout
  staticErr : FileRep k stderr .stderr
  references : ∀ pair ∈ ([(0x416fc8, stdin), (0x417108, stdin), (0x416fd0, stdout),
      (0x417208, stdout), (0x416fc0, stderr), (0x417008, stderr)] : List (Ptr × Ptr)),
    Readable k pair.1 8 ∧ memLoad k pair.1 64 = pair.2
  staticFds : ∀ fd ∈ ([0, 1, 2] : List Nat), DescriptorIs k fd (.tty s.pty)
  noThreads : Readable k 0x417361 1 ∧ memLoad k 0x417361 8 = 0
  needLocks : Readable k 0x417363 1 ∧ memLoad k 0x417363 8 = 0
  listLock : Readable k 0x4177b8 4 ∧ memLoad k 0x4177b8 32 = 0
  listHead : Readable k 0x4177c0 8 ∧ Writable Img.code k 0x4177c0 8
  links : Linked k 0 (memLoad k 0x4177c0 64) files
  distinct : (files.map (·.ptr)).Nodup
  kinds : (files.map (·.kind)).Nodup
  two : files.length ≤ 2
  heapFiles : ∀ f ∈ files, (f.kind = .checkpoint ∨ f.kind = .tokenizer) ∧
    owns k f.ptr allocationBytes ∧ FileRep k f.ptr f.kind ∧
    DescriptorIs k f.kind.fd (f.kind.target s.pty s.ckpt s.tok)
  slotsApart : ∀ f ∈ files, ∀ g ∈ files, f.ptr ≠ g.ptr →
    Apart k f.ptr allocationBytes g.ptr allocationBytes
  staticApart : ∀ f ∈ files, ∀ r ∈ ([(stdin, fileBytes), (stdout, fileBytes), (stderr, fileBytes),
    (0x4177c8, 8), (0x4177e0, 1032), (0x417c00, 1032)] : List (Ptr × Nat)),
    Apart k f.ptr allocationBytes r.1 r.2
  phaseValid : phase.valid s.systemLine s.userLine
  queue : ∃ tty, k.tty? s.pty = some tty ∧ tty.canonical = true ∧
    tty.remainingInput = phase.queue s.systemLine s.userLine s.tail
  eofFlag : phase = .eof ↔ (field k stdin 0 32 &&& 16) ≠ 0
  eofDrained : phase = .eof → field k stdin 8 64 = field k stdin 16 64
  budget : written s k + pending k stdout + pending k stderr ≤ Spec.Llama2c.outMax

theorem StdioInv.stderrLbf {s owns files phase k} (h : StdioInv s owns files phase k) :
    field k stderr 144 32 = 0xffffffff :=
  h.staticErr.stderrLbf rfl

theorem StdioInv.output_bound {s owns files phase k} (h : StdioInv s owns files phase k)
    (state : KernelState) (mem : state.external = k) :
    (LinuxUserPrelude.ttyWritten s.initial state s.pty).length ≤ Spec.Llama2c.outMax := by
  have budget := h.budget
  unfold LinuxUserPrelude.ttyWritten
  rw [mem, List.length_drop]
  change written s k ≤ _
  omega

theorem StdioInv.eof_read_disabled {s owns files k} (h : StdioInv s owns files .eof k) :
    (field k stdin 0 32 &&& 16) ≠ 0 ∧ field k stdin 8 64 = field k stdin 16 64 :=
  ⟨h.eofFlag.mp rfl, h.eofDrained rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio
