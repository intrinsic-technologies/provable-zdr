import ProvableZdr.Llama2c.Musl.Fmt.CutFree
import ProvableZdr.Llama2c.Musl.Stdio.FormatArgs
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Table

/-! # The formatting contracts  consumes

Three kinds of entry, in the house syscall-free style (`SatisfiesWithin image f
spec bound`, `Call.Returns`, `KeptBytes` footprints):

* `atof("0")`: **proved** (`atofZero`, `atofZero_noCut`).
* `sscanf(piece, "<0x%02hhX>", &byte_val)` and the three `sprintf` formats:
  **stated** (`sscanfSpec`, `sprintfSpec`). The specifications fix the frame
  sizes measured on the frozen ELF and B's functional results
  (`Formats.SscanfResult`, `Formats.SprintfResult`). Their proofs are open.
* `printf`/`fprintf` with a FILE target: **stated** relative to the FILE
  writes (`FileSink`, `FileFormatResult`). The formatting core reaches the FILE
  only through `__fwritex`; B discharges what those calls do to the FILE and
  the tty, and these proofs owe the byte sequence they receive
  (`renderTemplate`).

`Formats.lean` and `FormatArgs.lean` are B's and are used unchanged. -/

namespace ProvableZdr.Llama2c.Musl.Fmt
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open Stdio.Formats (Bytes ascii StringFormat ScanPiece PrintTemplate ArgKind scanFormat
  SprintfResult SscanfResult)

/-! ## `atof("0")` (proved) -/

/-- **atof("0")**, entry to return on the full image: XMM0 = binary64 `+0.0`,
x87 TOP and tags as at entry, FCW and MXCSR kept, callee-saved registers
restored, and writes only in the 0x21d8 ScanPiece.bytes below RSP. -/
theorem atofZero : SatisfiesWithin image "atof" Strtod.atofSpec (fun _ => 282) :=
  Strtod.atof_within

/- The same run reaches none of the 82 unlifted x87 sites in atof, strtod,
strtox, `__shlim`, `__floatscan` and decfloat: `Cuts.atof_avoids_cut_sites`. -/

/-! ## Frames measured on the frozen ELF

Maximum stack depth below the entry RSP, from a GDB instruction trace of the
frozen `runq` (`docs/status/llama2c-fmt.md`, "Measured paths"). -/

/-- `sscanf` through `vsscanf`, `vfscanf`, `__intscan`, `__shgetc`, `__uflow`,
`__toread`, `string_read`, `memchr` and `memcpy`. The traced depth is 1,040
ScanPiece.bytes (`vfscanf`'s entry RSP is 480 below sscanf's, and `__shgetc` → `__uflow`
→ `string_read` reaches 552 below that). The proof's callee regions need 1,112:
`__intscan`'s spec reserves a full `__shgetc` frame below its own, 632 ScanPiece.bytes
below `vfscanf`'s entry RSP. -/
def sscanfFrame : Nat := 1112

/-- `sprintf` through `vsprintf`, `vsnprintf`, `vfprintf`, `printf_core`
(twice), `pop_arg`, `strnlen`, `memchr`, `__towrite`, `__fwritex`, `sn_write`
and `memcpy`: 1,320 ScanPiece.bytes. -/
def sprintfFrame : Nat := 1320

/-- The stack below a call: `n` ScanPiece.bytes of scratch and the return slot, readable,
writable and physically injective. -/
def StackRoom (c : Call) (n : Nat) : Prop :=
  n ≤ c.rsp.toNat ∧ Region c.mem (c.rsp - BitVec.ofNat 64 n) (n + 8)

/-! ## `sscanf` (stated) -/

/-- A call of decode's `sscanf(piece, "<0x%02hhX>", &byte_val)`. -/
structure ScanCall extends Call where
  piece : ScanPiece

/-- The release format's static literal (B checked its ScanPiece.bytes against the ELF in
`Formats.scan_literal`). -/
abbrev scanFormatAddr : BitVec 64 := 0x413077

/-- Entry: the piece's ScanPiece.bytes as a C string at a nonzero address in RDI, the
format at RSI, the one-byte destination at a nonzero address in RDX (`vfscanf`
skips the store and the count for a null one), no vector arguments (AL = 0),
DF clear, the `.rodata` the path reads as in the ELF (`Scan.TableAt`: the digit
table and two jump-table words, in the 477 ScanPiece.bytes from `0x4148a4`), and the
ranges apart from each other and from the frame. Readability of the aligned words `memchr` reads
past the NUL follows from the C string (`Fmt.readable_word`). -/
def sscanfSpec : FnSpec KernelData where
  Ctx := ScanCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ StackRoom c.toCall sscanfFrame ∧
    v[22].get 1 = 0 ∧
    Stdio.Formats.CString m (word v 7) c.piece.bytes ∧ 0 < (word v 7).toNat ∧
    word v 6 = scanFormatAddr ∧ Stdio.Formats.CString m scanFormatAddr scanFormat ∧
    (word v 0).setWidth 8 = 0 ∧
    Writable code m (word v 2) 1 ∧ 0 < (word v 2).toNat ∧
    Apart m (word v 7) (c.piece.bytes.length + 1) (word v 2) 1 ∧
    Apart m (word v 7) (c.piece.bytes.length + 1) (c.rsp - BitVec.ofNat 64 sscanfFrame) (sscanfFrame + 8) ∧
    Apart m (word v 2) 1 (c.rsp - BitVec.ofNat 64 sscanfFrame) (sscanfFrame + 8) ∧
    Apart m scanFormatAddr (scanFormat.length + 1) (c.rsp - BitVec.ofNat 64 sscanfFrame) (sscanfFrame + 8) ∧
    Apart m scanFormatAddr (scanFormat.length + 1) (word v 2) 1 ∧
    Scan.TableAt m ∧
    Apart m 4278436#64 477 (c.rsp - BitVec.ofNat 64 sscanfFrame) (sscanfFrame + 8)
  post c o := SscanfResult c.piece (word c.args 2) c.toCall o ∧
    KeptBytes c.mem o.store [(word c.args 2, 1), (c.rsp - BitVec.ofNat 64 sscanfFrame, sscanfFrame)]

/-- The open obligation of task 2: decode's scan, for every piece class. -/
def SscanfObligation (bound : ScanCall → Nat) : Prop := SatisfiesWithin image "sscanf" sscanfSpec bound

/-! ## `sprintf` (stated) -/

/-- A call `sprintf(dst, template, a[, b])` for one of the three release formats. -/
structure PrintCall extends Call where
  format : StringFormat
  first : Bytes
  second : Bytes

/-- Entry: the destination at RDI with room for the rendered ScanPiece.bytes and the NUL,
the template's ScanPiece.bytes at RSI (B's `.pair` literal at 0x41309b, or chat's stack
template), the string arguments at RDX and RCX (RCX unused for `.user`), and
AL = 0. -/
def sprintfSpec : FnSpec KernelData where
  Ctx := PrintCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ StackRoom c.toCall sprintfFrame ∧
    Stdio.Formats.CString m (word v 6) c.format.template ∧
    Stdio.Formats.CString m (word v 2) c.first ∧
    (c.format.hasSecond = true → Stdio.Formats.CString m (word v 1) c.second) ∧
    (word v 0).setWidth 8 = 0 ∧
    Writable code m (word v 7) ((c.format.render c.first c.second).length + 1) ∧
    Apart m (word v 7) ((c.format.render c.first c.second).length + 1)
      (c.rsp - BitVec.ofNat 64 sprintfFrame) (sprintfFrame + 8) ∧
    Apart m (word v 7) ((c.format.render c.first c.second).length + 1) (word v 2) (c.first.length + 1) ∧
    (c.format.hasSecond = true →
      Apart m (word v 7) ((c.format.render c.first c.second).length + 1) (word v 1) (c.second.length + 1)) ∧
    Apart m (word v 7) ((c.format.render c.first c.second).length + 1) (word v 6) (c.format.template.length + 1)
  post c o := SprintfResult c.format c.first c.second (word c.args 7) c.toCall o ∧
    KeptBytes c.mem o.store [(word c.args 7, (c.format.render c.first c.second).length + 1),
      (c.rsp - BitVec.ofNat 64 sprintfFrame, sprintfFrame)]

/-- The open obligation of task 3 for the string targets. -/
def SprintfObligation (bound : PrintCall → Nat) : Prop := SatisfiesWithin image "sprintf" sprintfSpec bound

/-! ## FILE targets (stated relative to the FILE writes) -/

/-- A printed argument. -/
inductive ArgVal where
  | str (s : Bytes)
  | int (i : Int)

/-- `%d` of a C int. -/
def decimal (i : Int) : Bytes :=
  (if i < 0 then ascii "-" else []) ++ ascii (toString i.natAbs)

def ArgVal.render : ArgVal → Bytes
  | .str s => s
  | .int i => decimal i

/-- The ScanPiece.bytes a release print template produces for its arguments: literal
text with each `%s` or `%d` replaced by the next argument. -/
def renderTemplate : PrintTemplate → List ArgVal → Bytes
  | .piece, [a] => a.render
  | .assistant, [] => ascii "Assistant: "
  | .checkpoint, [a] => ascii "Couldn't open file " ++ a.render ++ ascii "\n"
  | .tokenizer, [a] => ascii "couldn't load " ++ a.render ++ ascii "\n"
  | .version, [a] => ascii "Bad version " ++ a.render ++ ascii ", need version 2\n"
  | .string f, [a, b] => f.render a.render b.render
  | .string f, [a] => f.render a.render []
  | _, _ => []

theorem render_pair (a b : Bytes) :
    renderTemplate (.string .pair) [.str a, .str b] = a ++ b := rfl

/-- What the FILE representation says about a stream: `Emits f out m m'`
when the stream at `f` has taken the ScanPiece.bytes `out` (into its buffer or the tty)
between the memories `m` and `m'`. B instantiates it from `StdioInv`. -/
structure FileSink where
  Emits : BitVec 64 → Bytes → KernelData → KernelData → Prop
  nil : ∀ f m, Emits f [] m m
  append : ∀ {f a b m₁ m₂ m₃}, Emits f a m₁ m₂ → Emits f b m₂ m₃ → Emits f (a ++ b) m₁ m₃

/-- The interface of `vfprintf(f, template, ap)` for the release templates. The
formatting core sends the rendered ScanPiece.bytes to the stream in order, through
`__fwritex` only; for `"%s%s"` the measured calls are
`(lit, 0), (prefix, 0), (a, |a|), (lit, 0), (prefix, 0), (b, |b|)`. When every
`__fwritex` call satisfies B's `Emits` for its ScanPiece.bytes and reports no error, the
call returns the rendered length. -/
def FileFormatResult (S : FileSink) (t : PrintTemplate) (args : List ArgVal) (f : BitVec 64) (c : Call)
    (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ S.Emits f (renderTemplate t args) c.mem o.store ∧
    word o.values 0 = BitVec.ofNat 64 (renderTemplate t args).length

/-- The argument kinds of each template agree with B's `PrintTemplate.args`. -/
def ArgVal.kind : ArgVal → ArgKind
  | .str _ => .pointer
  | .int _ => .int

end ProvableZdr.Llama2c.Musl.Fmt
