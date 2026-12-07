import ProvableZdr.Basic
import ProvableZdr.Llama2c.Img.Link
import LinuxUserProofs.Lift.Eval

/-! Representation at completed stdio operations in the frozen musl 1.2.6 LP64 image.
Field offsets are bytes. The caller supplies heap ownership and separation through
the live allocation predicate. Stack FILEs have their own representations. -/
namespace ProvableZdr.Llama2c.Musl.Stdio

open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs

abbrev Ptr := BitVec 64

def stdin : Ptr := 0x417120
def stdout : Ptr := 0x417220
def stderr : Ptr := 0x417020
def fileBytes : Nat := 232
def bufferBytes : Nat := 1024
def ungetBytes : Nat := 8
def allocationBytes := fileBytes + ungetBytes + bufferBytes

inductive FileKind where
  | stdin | stdout | stderr | checkpoint | tokenizer
  deriving DecidableEq

def FileKind.fd : FileKind → Nat
  | .stdin => 0 | .stdout => 1 | .stderr => 2 | .checkpoint => 3 | .tokenizer => 4

def FileKind.target (pty : TtyId) (ckpt tok : FileId) : FileKind → OpenTarget
  | .checkpoint => .file ckpt | .tokenizer => .file tok | _ => .tty pty

def DescriptorIs (k : KernelData) (fd : Nat) (target : OpenTarget) : Prop :=
  ∃ table entry description, k.currentFileTable? = some table ∧
    table.descriptors.get? fd = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some description ∧ description.target = target

def field (m : KernelData) (p : Ptr) (offset bits : Nat) := memLoad m (p + BitVec.ofNat 64 offset) bits

/-- Persistent FILE callbacks. The read-only heap FILE still has a write function
pointer. Its mode bits keep the write path dead. The first stdout write replaces
its callback with the ordinary one before issuing the winsize ioctl. -/
def Callbacks (k : KernelData) (p : Ptr) (kind : FileKind) : Prop :=
  field k p 24 64 = 0x40ef09 ∧ field k p 80 64 = 0x40eff7 ∧
  match kind with
  | .stdin => field k p 64 64 = 0x40ef2c ∧ field k p 72 64 = 0
  | .stdout => field k p 64 64 = 0 ∧
      (field k p 72 64 = 0x40f10a ∨ field k p 72 64 = 0x40efff)
  | .stderr => field k p 64 64 = 0 ∧ field k p 72 64 = 0x40efff
  | .checkpoint | .tokenizer => field k p 64 64 = 0x40ef2c ∧ field k p 72 64 = 0x40efff

def FileKind.buffer (p : Ptr) : FileKind → Ptr
  | .stdin => 0x4177e8 | .stdout => 0x417c08 | .stderr => 0x4177d0
  | .checkpoint | .tokenizer => p + BitVec.ofNat 64 (fileBytes + ungetBytes)

def FileKind.capacity : FileKind → Nat
  | .stderr => 0 | _ => bufferBytes

def FileKind.baseFlags : FileKind → BitVec 32
  | .stdin => 9 | .stdout | .stderr => 5 | .checkpoint | .tokenizer => 8

def ReadBounds (base pos last : Ptr) (size : Nat) : Prop :=
  (pos = 0 ∧ last = 0) ∨
    (base.toNat ≤ pos.toNat ∧ pos.toNat ≤ last.toNat ∧ last.toNat ≤ base.toNat + size)

def WriteBounds (buf base pos last : Ptr) (size : Nat) : Prop :=
  (base = 0 ∧ pos = 0 ∧ last = 0) ∨
    (buf.toNat ≤ base.toNat ∧ base.toNat ≤ pos.toNat ∧ pos.toNat ≤ last.toNat ∧
      last.toNat ≤ buf.toNat + size)

structure FileRep (k : KernelData) (p : Ptr) (kind : FileKind) : Prop where
  nonnull : p ≠ 0
  readable : Readable k p fileBytes
  writable : Writable Img.code k p fileBytes
  descriptor : field k p 120 32 = BitVec.ofNat 32 kind.fd
  getlnUnused : field k p 168 64 = 0
  lock : field k p 140 32 = -1
  /-- musl disables line buffering on its static stderr FILE. -/
  stderrLbf : kind = .stderr → field k p 144 32 = 0xffffffff
  flags : field k p 0 32 &&& ~~~(48 : BitVec 32) = kind.baseFlags
  callbacks : Callbacks k p kind
  buf : field k p 88 64 = kind.buffer p
  size : field k p 96 64 = BitVec.ofNat 64 kind.capacity
  bufLow : (kind.buffer p).toNat + kind.capacity ≤ Memory.userLimit
  bufRead : Readable k (kind.buffer p) kind.capacity
  bufWrite : Writable Img.code k (kind.buffer p) kind.capacity
  readBounds : ReadBounds (kind.buffer p) (field k p 8 64) (field k p 16 64) kind.capacity
  writeBounds : WriteBounds (kind.buffer p) (field k p 56 64) (field k p 40 64)
    (field k p 32 64) kind.capacity
  noPendingWrite : kind ≠ .stdout → kind ≠ .stderr → field k p 40 64 = field k p 56 64
  noPendingRead : kind = .stdout ∨ kind = .stderr → field k p 8 64 = field k p 16 64

structure OpenFileSlot where
  ptr : Ptr
  kind : FileKind

/-- The list contains heap FILEs only. The separate static pointers are visited
explicitly by musl. Each next/prev pair is the one in machine memory. -/
def Linked (k : KernelData) (prev head : Ptr) : List OpenFileSlot → Prop
  | [] => head = 0
  | f :: fs => head = f.ptr ∧ field k f.ptr 104 64 = prev ∧
      Linked k f.ptr (field k f.ptr 112 64) fs

end ProvableZdr.Llama2c.Musl.Stdio
