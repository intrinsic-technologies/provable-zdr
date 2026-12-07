import ProvableZdr.Llama2c.Musl.Fmt.Interface

/-! # Entry conditions for the release's three string formatters -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio.Formats

/-- One word in the read-only PT_LOAD of the frozen ELF. -/
structure ElfWord where
  addr : BitVec 64
  size : Nat

def ElfWord.value (w : ElfWord) : BitVec (8 * w.size) :=
  BitVec.ofNat _ (runqElf.readLE (w.addr.toNat - 0x400000) w.size)

def stateWord (k : ArgKind) : ElfWord := ⟨0x413c00 + BitVec.ofNat 64 (k.char - 65), 1⟩
def popWord (k : ArgKind) : ElfWord := ⟨k.entry, 4⟩
def conversionWord (k : ArgKind) : ElfWord := ⟨0x413af0 + BitVec.ofNat 64 (4 * (k.char - 65)), 4⟩
def lockAndLbf : ElfWord := ⟨0x413888, 8⟩

/-- Each formatter reads the bare state, the argument-loader rel32 and
the conversion rel32. The two jumps use their respective table bases. -/
theorem tableValues (k : ArgKind) :
    (stateWord k).value = BitVec.ofNat 8 k.code ∧
    (0x413aa8 : BitVec 64) + (popWord k).value.signExtend 64 = k.target ∧
    (0x413af0 : BitVec 64) + (conversionWord k).value.signExtend 64 =
      (match k with | .pointer => 0x409dd6 | .int => 0x409b57) := by
  cases k <;> unfold stateWord popWord conversionWord ElfWord.value <;> decide +kernel

theorem lockAndLbf_value : lockAndLbf.value = -1 := by decide +kernel

/-- The loader and the caller provide the bytes, and subsequent writes to
the destination and scratch frame cannot change them. -/
structure TableAt (m : KernelData) (w : ElfWord) (writes : List Range) : Prop where
  readable : Readable m w.addr w.size
  load : memLoad m w.addr (8 * w.size) = w.value
  apart : ∀ r ∈ writes, Apart m w.addr w.size r.1 r.2

abbrev payload (c : PrintCall) := c.format.render c.first c.second
abbrev scratch (c : PrintCall) : Range := (c.rsp - BitVec.ofNat 64 sprintfFrame, sprintfFrame)
abbrev output (c : PrintCall) : Range := (word c.args 7, (payload c).length + 1)

/-- The input may share storage with other inputs. Its live bytes must
survive the stack stores and all copies to the destination. -/
structure InputString (c : PrintCall) (p : BitVec 64) (s : Bytes) : Prop where
  cstring : ProvableZdr.Llama2c.CString c.mem p s
  frameApart : Apart c.mem p (s.length + 1) (scratch c).1 (scratch c).2
  dstApart : Apart c.mem p (s.length + 1) (output c).1 (output c).2

structure SprintfEntry (c : PrintCall) : Prop where
  returnable : c.Returnable
  stackRoom : StackRoom c.toCall sprintfFrame
  alignment : c.rsp.toNat % 16 = 8
  df : c.args[22].get 1 = 0
  al : (word c.args 0).setWidth 8 = 0
  fits : (payload c).length < 0x7fffffff
  dst : Region c.mem (output c).1 (output c).2
  dstApart : Apart c.mem (output c).1 (output c).2 (scratch c).1 (sprintfFrame + 8)
  format : InputString c (word c.args 6) c.format.template
  first : word c.args 2 ≠ 0 ∧ InputString c (word c.args 2) c.first
  second : c.format.hasSecond = true → word c.args 1 ≠ 0 ∧ InputString c (word c.args 1) c.second
  tables : ∀ w ∈ [lockAndLbf, stateWord .pointer, popWord .pointer, conversionWord .pointer],
    TableAt c.mem w [scratch c, output c]

def sprintfSpec : FnSpec KernelData where
  Ctx := PrintCall
  pre c v m := c.Holds v m ∧ SprintfEntry c
  post c o := SprintfResult c.format c.first c.second (output c).1 c.toCall o ∧
    KeptBytes c.mem o.store [output c, scratch c]

def SprintfObligation (bound : PrintCall → Nat) : Prop :=
  SatisfiesWithin image "sprintf" sprintfSpec bound

/-- The byte model of vsnprintf's cookie keeps the entire payload exactly
when there is also room for its terminator. -/
theorem fullOutput_iff (bs : Bytes) :
    snprintfBytes 0x7fffffff bs = bs ++ [0] ↔ bs.length < 0x7fffffff := by
  change bs.take 2147483646 ++ [0] = bs ++ [0] ↔ _
  rw [List.append_cancel_right_eq]
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_take] at hl
    omega
  · intro fits
    apply List.take_of_length_le
    omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
