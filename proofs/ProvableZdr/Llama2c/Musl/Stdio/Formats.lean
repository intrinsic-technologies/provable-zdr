import ProvableZdr.Llama2c.Musl.Stdio.Inv
import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Musl.Fn.CString

namespace ProvableZdr.Llama2c.Musl.Stdio.Formats

open X86 X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs

abbrev Bytes := List UInt8

def ascii (s : String) : Bytes := s.toUTF8.toList

/-- Exact byte contents, readable through the NUL, and no earlier terminator. -/
abbrev CString := ProvableZdr.Llama2c.CString

/-- The three formats routed through sprintf in encode and chat. The two prompt
templates are built on the stack, so these are byte identities. -/
inductive StringFormat where
  | pair | user | system
  deriving DecidableEq

def StringFormat.template : StringFormat → Bytes
  | .pair => ascii "%s%s"
  | .user => ascii "[INST] %s [/INST]"
  | .system => ascii "[INST] <<SYS>>\n%s\n<</SYS>>\n\n%s [/INST]"

def StringFormat.hasSecond : StringFormat → Bool
  | .user => false | _ => true

def StringFormat.render : StringFormat → Bytes → Bytes → Bytes
  | .pair, a, b => a ++ b
  | .user, a, _ => ascii "[INST] " ++ a ++ ascii " [/INST]"
  | .system, a, b => ascii "[INST] <<SYS>>\n" ++ a ++ ascii "\n<</SYS>>\n\n" ++ b ++ ascii " [/INST]"

/-- The size passed by vsprintf is INT_MAX. Only the actual output and its
terminator need to fit the destination allocated by the engine. -/
theorem rendered_size (f : StringFormat) (a b : Bytes) :
    (f.render a b).length = match f with
      | .pair => a.length + b.length
      | .user => 15 + a.length
      | .system => 34 + a.length + b.length := by
  have a₁ : (ascii "[INST] ").length = 7 := by decide +kernel
  have a₂ : (ascii " [/INST]").length = 8 := by decide +kernel
  have a₃ : (ascii "[INST] <<SYS>>\n").length = 15 := by decide +kernel
  have a₄ : (ascii "\n<</SYS>>\n\n").length = 11 := by decide +kernel
  cases f <;> simp only [StringFormat.render, List.length_append, a₁, a₂, a₃, a₄] <;> omega

structure TempFile (k : KernelData) (p : Ptr) : Prop where
  writable : Writable Img.code k p fileBytes
  readable : Readable k p fileBytes
  fd : field k p 120 32 = 0
  lock : field k p 140 32 = -1
  close : field k p 24 64 = 0
  seek : field k p 80 64 = 0
  prev : field k p 104 64 = 0
  next : field k p 112 64 = 0

/-- Construction-time vsscanf FILE. The live positions are set by string_read. -/
structure ScanFile (k : KernelData) (p src : Ptr) : Prop extends TempFile k p where
  readCallback : field k p 64 64 = 0x40bec5
  writeCallback : field k p 72 64 = 0
  buf : field k p 88 64 = src
  cookie : field k p 152 64 = src
  rpos : field k p 8 64 = 0
  rend : field k p 16 64 = 0
  size : field k p 96 64 = 0

/-- Construction-time vsnprintf FILE, including its two-word output cookie. -/
structure PrintFile (k : KernelData) (p buf cookie dst : Ptr) (remaining : Nat) : Prop extends TempFile k p where
  writeCallback : field k p 72 64 = 0x410192
  readCallback : field k p 64 64 = 0
  bufAddr : field k p 88 64 = buf
  bufSize : field k p 96 64 = 0
  cookieAddr : field k p 152 64 = cookie
  cookieSlot : Readable k cookie 16 ∧ Writable Img.code k cookie 16
  dest : memLoad k cookie 64 = dst
  available : memLoad k (cookie + 8) 64 = BitVec.ofNat 64 remaining
  lbf : field k p 144 32 = -1

def snprintfBytes (capacity : Nat) (rendered : Bytes) : Bytes :=
  if capacity = 0 then [] else rendered.take (capacity - 1) ++ [0]

theorem snprintfBytes_length (cap : Nat) (bs : Bytes) :
    (snprintfBytes cap bs).length ≤ cap := by
  unfold snprintfBytes
  split <;> simp_all <;> omega

/-- The two writes performed by sn_write have the same byte result as draining
the pending window followed by the new input, including truncation. -/
theorem sn_write_chunks (space : Nat) (pending fresh : Bytes) :
    pending.take space ++ fresh.take (space - (pending.take space).length) =
      (pending ++ fresh).take space := by
  simp [List.take_append]
  by_cases h : space ≤ pending.length
  · simp [Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]
  · simp [Nat.min_eq_right (by omega : pending.length ≤ space)]

/-- All success and failure classes encountered at decode's single scanf site.
A proper prefix of "<0x" reaches EOF during literal matching, while a different
byte is a matching failure. The encoded alternatives are the tokenizer's
uppercase two-digit byte tokens. -/
inductive ScanPiece where
  | encoded (hi lo : Fin 16)
  | short (prefixLength : Fin 3)
  | mismatch (position : Fin 3) (byte : UInt8) (rest : Bytes)
    (different : byte ≠ ([60, 48, 120] : Bytes)[position.val])

private def hexDigit (n : Fin 16) : UInt8 := UInt8.ofNat (if n.val < 10 then 48 + n.val else 55 + n.val)

def ScanPiece.bytes : ScanPiece → Bytes
  | .encoded h l => [60, 48, 120, hexDigit h, hexDigit l, 62]
  | .short n => ([60, 48, 120] : Bytes).take n.val
  | .mismatch i b suffix _ => ([60, 48, 120] : Bytes).take i.val ++ b :: suffix

def ScanPiece.result : ScanPiece → BitVec 32 × Option UInt8
  | .encoded h l => (1, some (UInt8.ofNat (16 * h.val + l.val)))
  | .short _ => (-1, none)
  | .mismatch .. => (0, none)

/-- Functional postconditions for the two *external* formatted string operations.
ABI frame and scratch footprints are additional obligations of the binary proofs. -/
def SprintfResult (f : StringFormat) (a b : Bytes) (dst : Ptr) (c : Call) (o : Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ CString o.store dst (f.render a b) ∧ word o.values 0 = BitVec.ofNat 64 (f.render a b).length

def SscanfResult (piece : ScanPiece) (dst : Ptr) (c : Call) (o : Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ word o.values 0 = piece.result.1.setWidth 64 ∧
  match piece.result.2 with
  | some value => memLoad o.store dst 8 = value.toBitVec
  | none => memLoad o.store dst 8 = memLoad c.mem dst 8

end ProvableZdr.Llama2c.Musl.Stdio.Formats
