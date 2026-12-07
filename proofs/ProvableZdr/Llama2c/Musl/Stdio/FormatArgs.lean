import Prelude.Bytes.Include
import ProvableZdr.Llama2c.Musl.Stdio.Formats

namespace ProvableZdr.Llama2c.Musl.Stdio.Formats

open X86 X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs

/-- The print directives retained by the release chat paths and their file-opening
diagnostics. The stack templates come from chat's selected sprintf call. -/
inductive PrintTemplate where
  | piece | assistant | checkpoint | tokenizer | version
  | string (f : StringFormat)
  deriving DecidableEq

inductive ArgKind where
  | pointer | int
  deriving DecidableEq

def PrintTemplate.bytes : PrintTemplate → Bytes
  | .piece => ascii "%s"
  | .assistant => ascii "Assistant: "
  | .checkpoint => ascii "Couldn't open file %s\n"
  | .tokenizer => ascii "couldn't load %s\n"
  | .version => ascii "Bad version %d, need version 2\n"
  | .string f => f.template

def PrintTemplate.args : PrintTemplate → List ArgKind
  | .assistant => []
  | .version => [.int]
  | .string .pair | .string .system => [.pointer, .pointer]
  | _ => [.pointer]

def PrintTemplate.address : PrintTemplate → Option Ptr
  | .piece => some 0x41309d
  | .assistant => some 0x4130b4
  | .checkpoint => some 0x413013
  | .tokenizer => some 0x413058
  | .version => some 0x413180
  | .string .pair => some 0x41309b
  | .string _ => none

def scanFormat := ascii "<0x%02hhX>"

/-- File offsets for the read-only PT_LOAD in the frozen executable are the
virtual addresses minus 0x400000 (program header 2). -/
def runqElf : Prelude.Bytes.Chunked := include_chunked_bytes "../../../../program/runq.elf"

private def fileBytesAt (address n : Nat) := runqElf.toListFrom (address - 0x400000) n

theorem rodata_header : runqElf.readLE 0xb0 4 = 1 ∧ runqElf.readLE 0xb4 4 = 4 ∧
    runqElf.readLE 0xb8 8 = 0x13000 ∧ runqElf.readLE 0xc0 8 = 0x413000 ∧
    runqElf.readLE 0xd0 8 = 0x2de8 := by decide +kernel

theorem literal_bytes (f : PrintTemplate) (p : Ptr) (h : f.address = some p) :
    fileBytesAt p.toNat (f.bytes.length + 1) = f.bytes ++ [0] := by
  cases f with
  | string f =>
    cases f <;> simp [PrintTemplate.address] at h <;> subst p <;> decide +kernel
  | _ => simp [PrintTemplate.address] at h; subst p; decide +kernel

theorem scan_literal : fileBytesAt 0x413077 (scanFormat.length + 1) = scanFormat ++ [0] := by decide +kernel

def ArgKind.code : ArgKind → Nat
  | .pointer => 9 | .int => 10

def ArgKind.char : ArgKind → Nat
  | .pointer => 115 | .int => 100

def ArgKind.target : ArgKind → Ptr
  | .pointer => 0x409159 | .int => 0x40906e

def ArgKind.entry (k : ArgKind) : Ptr := 0x413aa8 + BitVec.ofNat 64 (4*(k.code-9))

def ArgKind.displacement (k : ArgKind) := BitVec.ofNat 32 (runqElf.readLE (0x13aa8 + 4*(k.code-9)) 4)

/-- The initial row of vfprintf's states table and pop_arg's signed rel32
dispatch table agree on the two release argument classes. -/
theorem argument_dispatch (k : ArgKind) :
    runqElf.readLE (0x13c00 + k.char - 65) 1 = k.code ∧
    (0x413aa8 : Ptr) + k.displacement.signExtend 64 = k.target := by
  cases k <;> decide +kernel

/-- The finitely many variadic entry wrappers all supply zero, one or two
general-purpose arguments. A single va_list slot is eight bytes on this ABI. -/
theorem arity (f : PrintTemplate) : f.args.length ≤ 2 := by
  cases f with
  | string f => cases f <;> decide
  | _ => decide

def ArgKind.load (k : KernelData) (p : Ptr) : ArgKind → Ptr
  | .pointer => memLoad k p 64
  | .int => (memLoad k p 32).signExtend 64

def ArgKind.width : ArgKind → Nat
  | .pointer => 8 | .int => 4

/-- Only the GPR register-save area is live at these call sites. gp_offset
counts bytes from its start. The two directives in a template are consumed
in order. -/
structure RegisterArg (k : KernelData) (ap : Ptr) (kind : ArgKind) where
  index : Fin 6
  saveArea : Ptr
  apRead : Readable k ap 24
  gp : memLoad k ap 32 = BitVec.ofNat 32 (8 * index.val)
  base : memLoad k (ap+16) 64 = saveArea
  slot : Readable k (saveArea + BitVec.ofNat 64 (8 * index.val)) kind.width

structure PopCall extends Call where
  kind : ArgKind
  index : Fin 6
  saveArea : Ptr

def PopCall.slot (c : PopCall) := c.saveArea + BitVec.ofNat 64 (8*c.index.val)

def PopCall.newOffset (c : PopCall) := BitVec.ofNat 32 (8*(c.index.val + 1))

/-- Specialized register-save-area contract for pop_arg. The exact store
includes only the gp_offset field and the eight-byte union member. -/
def popSpec : FnSpec KernelData where
  Ctx := PopCall
  pre c v k := c.Holds v k ∧ c.Returnable ∧
    (word v 6).setWidth 32 = BitVec.ofNat 32 c.kind.code ∧
    Readable k c.kind.entry 4 ∧ memLoad k c.kind.entry 32 = c.kind.displacement ∧
    (∃ a : RegisterArg k (word v 2) c.kind, a.index = c.index ∧ a.saveArea = c.saveArea) ∧
    Writable Img.code k (word v 2) 4 ∧ Writable Img.code k (word v 7) 8 ∧
    Apart k c.slot c.kind.width (word v 2) 4 ∧ Apart k (word v 7) 8 (word v 2) 24 ∧
    Apart k c.rsp 8 (word v 7) 8 ∧ Apart k c.rsp 8 (word v 2) 4
  post c o := c.Returns o ∧
    o.store = memStore (memStore c.mem (word c.args 2) c.newOffset) (word c.args 7) (c.kind.load c.mem c.slot)

end ProvableZdr.Llama2c.Musl.Stdio.Formats
