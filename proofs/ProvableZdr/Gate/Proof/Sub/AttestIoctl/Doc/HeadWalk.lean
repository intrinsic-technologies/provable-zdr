import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadSteps
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadValue
import ProvableZdr.Gate.Census.Rows.F405e70
import ProvableZdr.Gate.Census.Rows.F406010
import ProvableZdr.Gate.Census.SpecialRows
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R405e70
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R406010
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Special
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W405e70
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W406010
import ProvableZdr.Gate.Proof.WriteCensus.SpecialRows
import ProvableZdr.Gate.Proof.Sub.Port.JumpExact

/-! # `Dec::head` (`0x405e70`), one instruction at a time: the facts

`Env`: the CALL state `a` of `head`, its arguments (output `o`, `Dec` at `d`, reply `raw` at `b`,
position `pos`). `Env.Ok`: what the walk needs of them (statement gaps #3/#4): the stack window
`[R-0x38, R)` (`R` = `rsp` at the CALL), the output, `Dec` and the reply inside the BSS, pairwise
apart, and `pos < 2^64`.

Facts at each PC of `head` (`HPos`) and of `take` called from it (`TPos`). Every position has
`Com`: `rsi = d`, `rbp r12 r13` of the CALL, and memory as at the CALL outside the writable set
`InW` (output, `Dec.pos`, stack window). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-! ### The activation -/

structure Env where
  a : KernelState
  o : Nat
  d : Nat
  b : Nat
  raw : ByteArray
  pos : Nat

/-- `rsp` at the CALL. -/
def Env.R (E : Env) : Nat := (E.a.regValue .rsp).toNat

/-- The byte `j` of the reply, `0` past its end. -/
def Env.at (E : Env) (j : Nat) : Nat := (E.raw.data.getD j 0).toNat

/-- The head byte. -/
abbrev Env.hd (E : Env) : Nat := E.at E.pos

structure Env.Ok (E : Env) : Prop where
  stk : 0x408038 ≤ E.R
  ro : E.R ≤ E.o
  rd : E.R ≤ E.d
  od : E.o + 0x18 ≤ E.d ∨ E.d + 0x20 ≤ E.o
  rb : E.R ≤ E.b
  oEnd : E.o + 0x18 ≤ 0x554728
  dEnd : E.d + 0x20 ≤ 0x554728
  ob : E.b + E.raw.size ≤ E.o ∨ E.o + 0x18 ≤ E.b
  db : E.b + E.raw.size ≤ E.d ∨ E.d + 0x20 ≤ E.b
  bEnd : E.b + E.raw.size ≤ 0x554728
  pos : E.pos < 2 ^ 64
  dec : DecAt E.a E.d E.b E.raw E.pos

/-! ### Facts -/

/-- The bytes `head` may write: the output, `Dec.pos`, the stack window. -/
def InW (E : Env) (x : Nat) : Prop :=
  (E.o ≤ x ∧ x < E.o + 0x18) ∨ (E.d + 0x10 ≤ x ∧ x < E.d + 0x18) ∨ (E.R - 0x38 ≤ x ∧ x < E.R)

/-- Memory as at the CALL outside the writable set. -/
def Mem (E : Env) (s : KernelState) : Prop :=
  ∀ x, ¬ InW E x → Control.gateByte s x = Control.gateByte E.a x

/-- Facts at every position. -/
structure Com (E : Env) (s : KernelState) : Prop where
  rsi : s.regValue .rsi = BitVec.ofNat 64 E.d
  rbp : s.regValue .rbp = E.a.regValue .rbp
  r12 : s.regValue .r12 = E.a.regValue .r12
  r13 : s.regValue .r13 = E.a.regValue .r13
  mem : Mem E s

/-- The stack word at `R - k`. -/
abbrev Env.sp (E : Env) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (E.R - k)

/-- The saved `r15 r14 rbx`. -/
def Slots (E : Env) (s : KernelState) : Prop :=
  AttestWord s (E.R - 16) (E.a.regValue .r15) ∧ AttestWord s (E.R - 24) (E.a.regValue .r14) ∧
    AttestWord s (E.R - 32) (E.a.regValue .rbx)

/-- `Dec.pos = q`. -/
def PosAt (E : Env) (s : KernelState) (q : Nat) : Prop :=
  AttestWord s (E.d + 0x10) (BitVec.ofNat 64 q)

/-- The body's frame: `rsp = R - 0x30` and the saved registers. -/
def Body (E : Env) (s : KernelState) : Prop :=
  s.regValue .rsp = E.sp 0x30 ∧ Slots E s

/-- A result `(major m, value v, next q)`; for majors 2, 3, 5 it is `cborHead`. -/
def Val (E : Env) (m v q : Nat) : Prop :=
  (m = 2 ∨ m = 3 ∨ m = 5 → CborHead E.raw E.pos m = some (v, q)) ∧ q ≤ E.raw.size ∧
    v < 2 ^ 64 ∧ m < 256

/-- An `Ok` result before its stores: major in `rbx`, value in `rax`. -/
def OkPre (E : Env) (s : KernelState) : Prop :=
  ∃ m v q, s.regValue .rbx = BitVec.ofNat 64 m ∧ s.regValue .rax = BitVec.ofNat 64 v ∧
    PosAt E s q ∧ Val E m v q

/-- An `Ok` result stored at the output. -/
def OkSt (E : Env) (s : KernelState) : Prop :=
  ∃ m v q, Control.gateByte s (E.o + 8) = some (UInt8.ofNat m) ∧
    AttestWord s (E.o + 0x10) (BitVec.ofNat 64 v) ∧ PosAt E s q ∧ Val E m v q

/-- The result tag stored. -/
def Res (E : Env) (s : KernelState) : Prop :=
  (Control.gateByte s E.o = some 0 ∧ OkSt E s) ∨ Control.gateByte s E.o = some 1

/-- The status flags. -/
abbrev fl (s : KernelState) : StatusFlags := StatusFlags.ofRFLAGS s.RFLAGS

/-- After the head byte: `pos < len`, `Dec.pos = pos + 1`, and the scan registers. -/
def Scan (E : Env) (s : KernelState) : Prop :=
  E.pos < E.raw.size ∧ PosAt E s (E.pos + 1) ∧ s.regValue .rax = BitVec.ofNat 64 E.raw.size ∧
    s.regValue .rcx = BitVec.ofNat 64 E.pos ∧ s.regValue .rdx = BitVec.ofNat 64 E.b ∧
    s.regValue .r9 = BitVec.ofNat 64 (E.pos + 1)

/-- The long forms `ai = 24 + j`, `j = 1, 2, 3` (`k = 2^j` bytes through `take`). -/
inductive TS where
  | k2 | k4 | k8
  deriving DecidableEq

def TS.k : TS → Nat
  | .k2 => 2 | .k4 => 4 | .k8 => 8

def TS.ai : TS → Nat
  | .k2 => 25 | .k4 => 26 | .k8 => 27

/-- The CALL of `take`. -/
def TS.call : TS → BitVec 64
  | .k2 => 0x405fa8 | .k4 => 0x405f35 | .k8 => 0x405f6f

/-- The facts of the long forms before the CALL of `take`. -/
def Long (E : Env) (t : TS) (s : KernelState) : Prop :=
  E.pos < E.raw.size ∧ PosAt E s (E.pos + 1) ∧ s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
    E.hd % 32 = t.ai ∧ E.hd / 32 ≠ 6 ∧ E.hd / 32 ≠ 7

/-- `take`'s result in the body's frame (`[R-0x30, R-0x20)`). -/
def TakeOut (E : Env) (t : TS) (s : KernelState) : Prop :=
  AttestWord s (E.R - 0x30) 0 ∨
    (AttestWord s (E.R - 0x30) (BitVec.ofNat 64 (E.b + E.pos + 1)) ∧
      AttestWord s (E.R - 0x28) (BitVec.ofNat 64 t.k) ∧ PosAt E s (E.pos + 1 + t.k) ∧
      E.pos + 1 + t.k ≤ E.raw.size)

/-- After `take` returned. -/
def After (E : Env) (t : TS) (s : KernelState) : Prop :=
  Body E s ∧ s.regValue .r15 = BitVec.ofNat 64 E.o ∧ s.regValue .r14 = BitVec.ofNat 64 E.d ∧
    s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.pos < E.raw.size ∧ E.hd % 32 = t.ai ∧
    E.hd / 32 ≠ 6 ∧ E.hd / 32 ≠ 7

/-- `take` returned `Some`, its pointer loaded: the `k` bytes after the head byte. -/
def SomeAt (E : Env) (t : TS) (s : KernelState) : Prop :=
  After E t s ∧ PosAt E s (E.pos + 1 + t.k) ∧ E.pos + 1 + t.k ≤ E.raw.size ∧
    s.regValue .rax = BitVec.ofNat 64 (E.b + E.pos + 1)


/-- An `Ok` result with `r14 = d` (the long forms, before the strict test). -/
def OkPreL (E : Env) (s : KernelState) : Prop :=
  Body E s ∧ s.regValue .rdi = BitVec.ofNat 64 E.o ∧ s.regValue .r14 = BitVec.ofNat 64 E.d ∧
    OkPre E s

/-- The registers and facts of the error exits. -/
def Er (E : Env) (s : KernelState) : Prop :=
  Body E s ∧ s.regValue .rdi = BitVec.ofNat 64 E.o

/-! ### Positions of `head` -/

inductive HPos where
  | e70 | e72 | e74 | e75 | e79 | e7d | e81 | e84 | e8a | e8d | e92 | e96 | e9a | e9d | ea0 | ea4
  | ea7 | ea9 | eac | eb2 | eb6 | eb8 | ebc | ebf | ec3 | ec5 | ec9 | ecb | ed1 | ed5 | ed9 | edb
  | ee0 | ee4 | ee8 | eec | ef2 | efa | efd | eff | f04 | f08 | f0c | f10 | f12 | f16 | f1c
  | f1e | f22
  | l0 (t : TS) | l1 (t : TS) | l2 (t : TS) | l3 (t : TS) | lc (t : TS)
  | a0 (t : TS) | a1 (t : TS) | a2 (t : TS) | a3 (t : TS) | a4 (t : TS) | a5 (t : TS)
  | f56 | f58 | f5a | f5f | f88 | f8b | f8e | f91 | f95 | f98 | fc1 | fc4 | fc8 | fcb
  | fd0 | fd3 | fd7 | fdd | fe1 | fe3 | fe5 | fe9 | fea | fec | fee | fef | ff4 | ff7 | ffb

/-- `mov r15, rdi`, `mov rdi, rsp`, `mov edx, k`, `mov r14, rsi`, `call take`. -/
def TS.l0 : TS → BitVec 64
  | .k2 => 0x405f9a | .k4 => 0x405f27 | .k8 => 0x405f61

/-- The return address of `take`, then `test rax, rax`, `je`, `cmp [rsp+8], k`, `jne`,
`mov rdi, r15`. -/
def TS.a0 : TS → BitVec 64
  | .k2 => 0x405fad | .k4 => 0x405f3a | .k8 => 0x405f74

def HPos.pc : HPos → BitVec 64
  | .e70 => 0x405e70 | .e72 => 0x405e72 | .e74 => 0x405e74 | .e75 => 0x405e75
  | .e79 => 0x405e79 | .e7d => 0x405e7d | .e81 => 0x405e81 | .e84 => 0x405e84
  | .e8a => 0x405e8a | .e8d => 0x405e8d | .e92 => 0x405e92 | .e96 => 0x405e96
  | .e9a => 0x405e9a | .e9d => 0x405e9d | .ea0 => 0x405ea0 | .ea4 => 0x405ea4
  | .ea7 => 0x405ea7 | .ea9 => 0x405ea9 | .eac => 0x405eac | .eb2 => 0x405eb2
  | .eb6 => 0x405eb6 | .eb8 => 0x405eb8 | .ebc => 0x405ebc | .ebf => 0x405ebf
  | .ec3 => 0x405ec3 | .ec5 => 0x405ec5 | .ec9 => 0x405ec9 | .ecb => 0x405ecb
  | .ed1 => 0x405ed1 | .ed5 => 0x405ed5 | .ed9 => 0x405ed9 | .edb => 0x405edb
  | .ee0 => 0x405ee0 | .ee4 => 0x405ee4 | .ee8 => 0x405ee8 | .eec => 0x405eec
  | .ef2 => 0x405ef2 | .efa => 0x405efa | .efd => 0x405efd | .eff => 0x405eff
  | .f04 => 0x405f04 | .f08 => 0x405f08 | .f0c => 0x405f0c | .f10 => 0x405f10
  | .f12 => 0x405f12 | .f16 => 0x405f16 | .f1c => 0x405f1c | .f1e => 0x405f1e
  | .f22 => 0x405f22
  | .l0 t => t.l0 | .l1 t => t.l0 + 3 | .l2 t => t.l0 + 6 | .l3 t => t.l0 + 11 | .lc t => t.call
  | .a0 t => t.a0 | .a1 t => t.a0 + 4 | .a2 t => t.a0 + 7 | .a3 t => t.a0 + (if t = .k4 then 13 else 9)
  | .a4 t => t.a0 + (if t = .k4 then 19 else 15)
  | .a5 t => t.a0 + (if t = .k4 then 25 else 17)
  | .f56 => 0x405f56 | .f58 => 0x405f58 | .f5a => 0x405f5a | .f5f => 0x405f5f
  | .f88 => 0x405f88 | .f8b => 0x405f8b | .f8e => 0x405f8e | .f91 => 0x405f91
  | .f95 => 0x405f95 | .f98 => 0x405f98 | .fc1 => 0x405fc1 | .fc4 => 0x405fc4
  | .fc8 => 0x405fc8 | .fcb => 0x405fcb | .fd0 => 0x405fd0 | .fd3 => 0x405fd3
  | .fd7 => 0x405fd7 | .fdd => 0x405fdd | .fe1 => 0x405fe1 | .fe3 => 0x405fe3
  | .fe5 => 0x405fe5 | .fe9 => 0x405fe9 | .fea => 0x405fea | .fec => 0x405fec
  | .fee => 0x405fee | .fef => 0x405fef | .ff4 => 0x405ff4 | .ff7 => 0x405ff7
  | .ffb => 0x405ffb

/-- The prologue's registers before the pushes. -/
def Entry (E : Env) (s : KernelState) : Prop :=
  s.regValue .rdi = BitVec.ofNat 64 E.o ∧ PosAt E s E.pos

/-- The facts at a position, besides `RIP` and `Com`. -/
def HPos.facts (E : Env) : HPos → KernelState → Prop
  | .e70, s => s.regValue .rsp = E.sp 8 ∧ Entry E s ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      s.regValue .r14 = E.a.regValue .r14 ∧ s.regValue .r15 = E.a.regValue .r15
  | .e72, s => s.regValue .rsp = E.sp 16 ∧ Entry E s ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      s.regValue .r14 = E.a.regValue .r14 ∧ AttestWord s (E.R - 16) (E.a.regValue .r15)
  | .e74, s => s.regValue .rsp = E.sp 24 ∧ Entry E s ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      AttestWord s (E.R - 16) (E.a.regValue .r15) ∧ AttestWord s (E.R - 24) (E.a.regValue .r14)
  | .e75, s => s.regValue .rsp = E.sp 32 ∧ Entry E s ∧ Slots E s
  | .e79, s => Body E s ∧ Entry E s
  | .e7d, s => Body E s ∧ Entry E s ∧ s.regValue .rax = BitVec.ofNat 64 E.raw.size
  | .e81, s => Body E s ∧ Entry E s ∧ s.regValue .rax = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rcx = BitVec.ofNat 64 E.pos
  | .e84, s => Body E s ∧ Entry E s ∧ s.regValue .rax = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rcx = BitVec.ofNat 64 E.pos ∧ (fl s).CF = decide (E.pos < E.raw.size)
  | .e8a, s => Body E s ∧ Entry E s ∧ s.regValue .rax = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rcx = BitVec.ofNat 64 E.pos ∧ E.pos < E.raw.size
  | .e8d, s => Body E s ∧ Entry E s ∧ s.regValue .rax = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rcx = BitVec.ofNat 64 E.pos ∧ E.pos < E.raw.size ∧
      s.regValue .rdx = BitVec.ofNat 64 E.b
  | .e92, s => Body E s ∧ Entry E s ∧ s.regValue .rax = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rcx = BitVec.ofNat 64 E.pos ∧ E.pos < E.raw.size ∧
      s.regValue .rdx = BitVec.ofNat 64 E.b ∧ s.regValue .r8 = BitVec.ofNat 64 E.hd
  | .e96, s => Body E s ∧ Entry E s ∧ s.regValue .rax = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rcx = BitVec.ofNat 64 E.pos ∧ E.pos < E.raw.size ∧
      s.regValue .rdx = BitVec.ofNat 64 E.b ∧ s.regValue .r8 = BitVec.ofNat 64 E.hd ∧
      s.regValue .r9 = BitVec.ofNat 64 (E.pos + 1)
  | .e9a, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 E.hd
  | .e9d, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 E.hd ∧
      s.regValue .rbx = BitVec.ofNat 64 E.hd
  | .ea0, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 E.hd ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32)
  | .ea4, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32)
  | .ea7, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ (fl s).ZF = decide (E.hd / 32 = 7)
  | .ea9, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.hd / 32 ≠ 7
  | .eac, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.hd / 32 ≠ 7 ∧
      (fl s).ZF = decide (E.hd / 32 = 6)
  | .eb2, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6
  | .eb6, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧
      (fl s).CF = decide (E.hd % 32 < 24)
  | .eb8, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧
      E.hd % 32 < 24
  | .ebc, s => Er E s ∧ OkPre E s
  | .ebf, s => Er E s ∧ ∃ m v q, s.regValue .rax = BitVec.ofNat 64 v ∧
      Control.gateByte s (E.o + 8) = some (UInt8.ofNat m) ∧ PosAt E s q ∧ Val E m v q
  | .ec3, s => Er E s ∧ OkSt E s
  | .ec5, s => Er E s ∧ E.pos < E.raw.size ∧ PosAt E s (E.pos + 1) ∧
      s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧ E.hd / 32 = 7
  | .ec9, s => Er E s ∧ E.pos < E.raw.size ∧ PosAt E s (E.pos + 1) ∧
      s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧ E.hd / 32 = 7 ∧
      (s.regValue .rax).setWidth 8 = BitVec.ofNat 8 (E.hd % 32 + 236)
  | .ecb, s => Er E s ∧ E.pos < E.raw.size ∧ PosAt E s (E.pos + 1) ∧
      s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧ E.hd / 32 = 7 ∧
      (fl s).CF = decide ((E.hd % 32 + 236) % 256 < 3)
  | .ed1, s => Er E s ∧ E.pos < E.raw.size ∧ PosAt E s (E.pos + 1) ∧
      s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧ E.hd / 32 = 7 ∧ 20 ≤ E.hd % 32 ∧
      E.hd % 32 ≤ 22
  | .ed5, s => Er E s ∧ E.pos < E.raw.size ∧ PosAt E s (E.pos + 1) ∧
      s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧ E.hd / 32 = 7 ∧ 20 ≤ E.hd % 32 ∧
      E.hd % 32 ≤ 22 ∧ Control.gateByte s (E.o + 8) = some 7
  | .ed9, s => Er E s ∧ OkSt E s
  | .edb, s => Er E s ∧ OkSt E s ∧ (s.regValue .rax).setWidth 8 = 0
  | .ee0, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧
      24 ≤ E.hd % 32
  | .ee4, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧
      24 ≤ E.hd % 32
  | .ee8, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32 - 24) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧
      24 ≤ E.hd % 32
  | .eec, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32 - 24) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧
      24 ≤ E.hd % 32 ∧ condHolds 7 (fl s) = decide (3 < E.hd % 32 - 24)
  | .ef2, s => Er E s ∧ Scan E s ∧ s.regValue .r8 = BitVec.ofNat 64 (E.hd % 32 - 24) ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧ E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧
      24 ≤ E.hd % 32 ∧ E.hd % 32 ≤ 27
  | .efa, s => Er E s ∧ Scan E s ∧ s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
      E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧ E.hd % 32 = 24
  | .efd, s => Er E s ∧ Scan E s ∧ s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
      E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧ E.hd % 32 = 24 ∧
      (fl s).CF = decide (E.pos + 1 < E.raw.size)
  | .eff, s => Er E s ∧ Scan E s ∧ s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
      E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧ E.hd % 32 = 24 ∧ E.pos + 1 < E.raw.size
  | .f04, s => Er E s ∧ PosAt E s (E.pos + 1) ∧ s.regValue .rcx = BitVec.ofNat 64 E.pos ∧
      s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
      E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧ E.hd % 32 = 24 ∧ E.pos + 1 < E.raw.size ∧
      s.regValue .rax = BitVec.ofNat 64 (E.at (E.pos + 1))
  | .f08, s => Er E s ∧ PosAt E s (E.pos + 1) ∧ s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
      E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧ E.hd % 32 = 24 ∧ E.pos + 1 < E.raw.size ∧
      s.regValue .rax = BitVec.ofNat 64 (E.at (E.pos + 1)) ∧
      s.regValue .rcx = BitVec.ofNat 64 (E.pos + 2)
  | .f0c, s => Er E s ∧ PosAt E s (E.pos + 2) ∧ s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
      E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧ E.hd % 32 = 24 ∧ E.pos + 1 < E.raw.size ∧
      s.regValue .rax = BitVec.ofNat 64 (E.at (E.pos + 1))
  | .f10, s => Er E s ∧ PosAt E s (E.pos + 2) ∧ s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
      E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧ E.hd % 32 = 24 ∧ E.pos + 1 < E.raw.size ∧
      s.regValue .rax = BitVec.ofNat 64 (E.at (E.pos + 1)) ∧
      condHolds 7 (fl s) = decide (23 < E.at (E.pos + 1))
  | .f12, s => Er E s ∧ PosAt E s (E.pos + 2) ∧ s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
      E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧ E.hd % 32 = 24 ∧ E.pos + 1 < E.raw.size ∧
      s.regValue .rax = BitVec.ofNat 64 (E.at (E.pos + 1))
  | .f16, s => Er E s ∧ PosAt E s (E.pos + 2) ∧ s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
      E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧ E.hd % 32 = 24 ∧ E.pos + 1 < E.raw.size ∧
      s.regValue .rax = BitVec.ofNat 64 (E.at (E.pos + 1)) ∧ (fl s).ZF = true
  | .f1c, s => Er E s ∧ PosAt E s (E.pos + 2) ∧ s.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) ∧
      E.hd / 32 ≠ 7 ∧ E.hd / 32 ≠ 6 ∧ E.hd % 32 = 24 ∧ E.pos + 1 < E.raw.size ∧
      s.regValue .rax = BitVec.ofNat 64 (E.at (E.pos + 1))
  | .f1e, s => Er E s
  | .f22, s => Er E s
  | .l0 t, s => Er E s ∧ Long E t s
  | .l1 t, s => Er E s ∧ Long E t s ∧ s.regValue .r15 = BitVec.ofNat 64 E.o
  | .l2 t, s => Body E s ∧ Long E t s ∧ s.regValue .r15 = BitVec.ofNat 64 E.o ∧
      s.regValue .rdi = E.sp 0x30
  | .l3 t, s => Body E s ∧ Long E t s ∧ s.regValue .r15 = BitVec.ofNat 64 E.o ∧
      s.regValue .rdi = E.sp 0x30 ∧ s.regValue .rdx = BitVec.ofNat 64 t.k
  | .lc t, s => Body E s ∧ Long E t s ∧ s.regValue .r15 = BitVec.ofNat 64 E.o ∧
      s.regValue .rdi = E.sp 0x30 ∧ s.regValue .rdx = BitVec.ofNat 64 t.k ∧
      s.regValue .r14 = BitVec.ofNat 64 E.d
  | .a0 t, s => After E t s ∧ TakeOut E t s
  | .a1 t, s => After E t s ∧
      (s.regValue .rax = 0 ∨
        (AttestWord s (E.R - 0x28) (BitVec.ofNat 64 t.k) ∧ PosAt E s (E.pos + 1 + t.k) ∧
          E.pos + 1 + t.k ≤ E.raw.size ∧ s.regValue .rax = BitVec.ofNat 64 (E.b + E.pos + 1)))
  | .a2 t, s => After E t s ∧
      ((fl s).ZF = true ∨
        (AttestWord s (E.R - 0x28) (BitVec.ofNat 64 t.k) ∧ PosAt E s (E.pos + 1 + t.k) ∧
          E.pos + 1 + t.k ≤ E.raw.size ∧ s.regValue .rax = BitVec.ofNat 64 (E.b + E.pos + 1) ∧
          (fl s).ZF = false))
  | .a3 t, s => After E t s ∧ AttestWord s (E.R - 0x28) (BitVec.ofNat 64 t.k) ∧
      PosAt E s (E.pos + 1 + t.k) ∧ E.pos + 1 + t.k ≤ E.raw.size ∧
      s.regValue .rax = BitVec.ofNat 64 (E.b + E.pos + 1)
  | .a4 t, s => After E t s ∧ PosAt E s (E.pos + 1 + t.k) ∧ E.pos + 1 + t.k ≤ E.raw.size ∧
      s.regValue .rax = BitVec.ofNat 64 (E.b + E.pos + 1) ∧ (fl s).ZF = true
  | .a5 t, s => SomeAt E t s
  | .f56, s => SomeAt E .k4 s ∧ s.regValue .rdi = BitVec.ofNat 64 E.o
  | .f58, s => After E .k4 s ∧ PosAt E s (E.pos + 5) ∧ E.pos + 5 ≤ E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 E.o ∧ ∃ w : BitVec 32, s.regValue .rax = w.setWidth 64 ∧
        ∀ i (_ : i < 4), (storedByte w i).toNat = E.at (E.pos + 1 + i)
  | .f5a, s => OkPreL E s
  | .f5f, s => OkPreL E s
  | .f88, s => SomeAt E .k8 s ∧ s.regValue .rdi = BitVec.ofNat 64 E.o
  | .f8b, s => After E .k8 s ∧ PosAt E s (E.pos + 9) ∧ E.pos + 9 ≤ E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 E.o ∧
        ∀ i (_ : i < 8), (storedByte (s.regValue .rax) i).toNat = E.at (E.pos + 1 + i)
  | .f8e, s => OkPreL E s
  | .f91, s => OkPreL E s
  | .f95, s => OkPreL E s
  | .f98, s => OkPreL E s
  | .fc1, s => SomeAt E .k2 s ∧ s.regValue .rdi = BitVec.ofNat 64 E.o
  | .fc4, s => After E .k2 s ∧ PosAt E s (E.pos + 3) ∧ E.pos + 3 ≤ E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 E.o ∧ ∃ w : BitVec 16, s.regValue .rax = w.setWidth 64 ∧
        (storedByte w 0).toNat = E.at (E.pos + 1) ∧ (storedByte w 1).toNat = E.at (E.pos + 2)
  | .fc8, s => After E .k2 s ∧ PosAt E s (E.pos + 3) ∧ E.pos + 3 ≤ E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 E.o ∧ ∃ w : BitVec 16,
        (s.regValue .rax).setWidth 16 = w.rotateLeft 8 ∧
        (storedByte w 0).toNat = E.at (E.pos + 1) ∧ (storedByte w 1).toNat = E.at (E.pos + 2)
  | .fcb, s => OkPreL E s
  | .fd0, s => OkPreL E s
  | .fd3, s => OkPreL E s
  | .fd7, s => OkPreL E s ∧ (fl s).ZF = true
  | .fdd, s => Er E s
  | .fe1, s => Er E s
  | .fe3, s => Er E s ∧ ((OkSt E s ∧ (s.regValue .rax).setWidth 8 = 0) ∨
      (s.regValue .rax).setWidth 8 = 1)
  | .fe5, s => Body E s ∧ Res E s
  | .fe9, s => s.regValue .rsp = E.sp 32 ∧ Slots E s ∧ Res E s
  | .fea, s => s.regValue .rsp = E.sp 24 ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      AttestWord s (E.R - 16) (E.a.regValue .r15) ∧ AttestWord s (E.R - 24) (E.a.regValue .r14) ∧
      Res E s
  | .fec, s => s.regValue .rsp = E.sp 16 ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      s.regValue .r14 = E.a.regValue .r14 ∧ AttestWord s (E.R - 16) (E.a.regValue .r15) ∧ Res E s
  | .fee, s => s.regValue .rsp = E.sp 8 ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      s.regValue .r14 = E.a.regValue .r14 ∧ s.regValue .r15 = E.a.regValue .r15 ∧ Res E s
  | .fef, s => Body E s ∧ s.regValue .r15 = BitVec.ofNat 64 E.o
  | .ff4, s => Body E s ∧ s.regValue .r15 = BitVec.ofNat 64 E.o
  | .ff7, s => Body E s ∧ s.regValue .r15 = BitVec.ofNat 64 E.o ∧
      s.regValue .rdi = BitVec.ofNat 64 E.o
  | .ffb, s => Er E s

def HPos.holds (E : Env) (p : HPos) (s : KernelState) : Prop :=
  s.RIP = p.pc ∧ Com E s ∧ p.facts E s

/-! ### Positions of `take` (called from `head`) -/

/-! ### Transfer lemmas -/

theorem Mem.same {E : Env} {x y : KernelState} (ms : ∀ z, Control.gateByte y z = Control.gateByte x z)
    (h : Mem E x) : Mem E y :=
  fun z hz => (ms z).trans (h z hz)

theorem Mem.store {E : Env} {x y : KernelState} {A n : Nat}
    (kept : ∀ z, ¬ (A ≤ z ∧ z < A + n) → Control.gateByte y z = Control.gateByte x z)
    (inW : ∀ z, A ≤ z → z < A + n → InW E z) (h : Mem E x) : Mem E y := by
  intro z hz
  by_cases hin : A ≤ z ∧ z < A + n
  · exact (hz (inW z hin.1 hin.2)).elim
  · exact (kept z hin).trans (h z hz)

theorem Com.of {E : Env} {x y : KernelState} {A : List X86.Syntax.Reg}
    (ks : ∀ r, r ∉ A → y.regValue r = x.regValue r)
    (hA : X86.Syntax.Reg.rsi ∉ A ∧ X86.Syntax.Reg.rbp ∉ A ∧ X86.Syntax.Reg.r12 ∉ A ∧
      X86.Syntax.Reg.r13 ∉ A)
    (c : Com E x) (mem : Mem E y) : Com E y :=
  ⟨(ks _ hA.1).trans c.rsi, (ks _ hA.2.1).trans c.rbp, (ks _ hA.2.2.1).trans c.r12,
    (ks _ hA.2.2.2).trans c.r13, mem⟩

theorem AttestWord.of_same {x y : KernelState} {a : Nat} {v : BitVec 64}
    (ms : ∀ z, Control.gateByte y z = Control.gateByte x z) (w : AttestWord x a v) :
    AttestWord y a v :=
  fun j hj => (ms _).trans (w j hj)

theorem Slots.same {E : Env} {x y : KernelState} (ms : ∀ z, Control.gateByte y z = Control.gateByte x z)
    (h : Slots E x) : Slots E y :=
  ⟨AttestWord.of_same ms h.1, AttestWord.of_same ms h.2.1, AttestWord.of_same ms h.2.2⟩

theorem PosAt.same {E : Env} {x y : KernelState} {q : Nat}
    (ms : ∀ z, Control.gateByte y z = Control.gateByte x z) (h : PosAt E x q) : PosAt E y q :=
  AttestWord.of_same ms h

theorem Body.of {E : Env} {x y : KernelState} (rsp : y.regValue .rsp = x.regValue .rsp)
    (ms : ∀ z, Control.gateByte y z = Control.gateByte x z) (h : Body E x) : Body E y :=
  ⟨rsp.trans h.1, Slots.same ms h.2⟩

theorem Er.of {E : Env} {x y : KernelState} (rsp : y.regValue .rsp = x.regValue .rsp)
    (rdi : y.regValue .rdi = x.regValue .rdi)
    (ms : ∀ z, Control.gateByte y z = Control.gateByte x z) (h : Er E x) : Er E y :=
  ⟨h.1.of rsp ms, rdi.trans h.2⟩

theorem OkSt.same {E : Env} {x y : KernelState} (ms : ∀ z, Control.gateByte y z = Control.gateByte x z)
    (h : OkSt E x) : OkSt E y := by
  obtain ⟨m, v, q, b8, w, p, val⟩ := h
  exact ⟨m, v, q, (ms _).trans b8, AttestWord.of_same ms w, PosAt.same ms p, val⟩

theorem Res.same {E : Env} {x y : KernelState} (ms : ∀ z, Control.gateByte y z = Control.gateByte x z)
    (h : Res E x) : Res E y := by
  rcases h with ⟨t, ok⟩ | t
  · exact .inl ⟨(ms _).trans t, ok.same ms⟩
  · exact .inr ((ms _).trans t)

theorem OkPre.of {E : Env} {x y : KernelState} (rbx : y.regValue .rbx = x.regValue .rbx)
    (rax : y.regValue .rax = x.regValue .rax)
    (ms : ∀ z, Control.gateByte y z = Control.gateByte x z) (h : OkPre E x) : OkPre E y := by
  obtain ⟨m, v, q, b, a, p, val⟩ := h
  exact ⟨m, v, q, rbx.trans b, rax.trans a, PosAt.same ms p, val⟩

theorem Scan.of {E : Env} {x y : KernelState} {A : List X86.Syntax.Reg}
    (ks : ∀ r, r ∉ A → y.regValue r = x.regValue r)
    (hA : X86.Syntax.Reg.rax ∉ A ∧ X86.Syntax.Reg.rcx ∉ A ∧ X86.Syntax.Reg.rdx ∉ A ∧
      X86.Syntax.Reg.r9 ∉ A)
    (ms : ∀ z, Control.gateByte y z = Control.gateByte x z) (h : Scan E x) : Scan E y :=
  ⟨h.1, PosAt.same ms h.2.1, (ks _ hA.1).trans h.2.2.1, (ks _ hA.2.1).trans h.2.2.2.1,
    (ks _ hA.2.2.1).trans h.2.2.2.2.1, (ks _ hA.2.2.2).trans h.2.2.2.2.2⟩

theorem Long.of {E : Env} {t : TS} {x y : KernelState} (rbx : y.regValue .rbx = x.regValue .rbx)
    (ms : ∀ z, Control.gateByte y z = Control.gateByte x z) (h : Long E t x) : Long E t y :=
  ⟨h.1, PosAt.same ms h.2.1, rbx.trans h.2.2.1, h.2.2.2⟩

theorem After.of {E : Env} {t : TS} {x y : KernelState} {A : List X86.Syntax.Reg}
    (ks : ∀ r, r ∉ A → y.regValue r = x.regValue r)
    (hA : X86.Syntax.Reg.rsp ∉ A ∧ X86.Syntax.Reg.r15 ∉ A ∧ X86.Syntax.Reg.r14 ∉ A ∧
      X86.Syntax.Reg.rbx ∉ A)
    (ms : ∀ z, Control.gateByte y z = Control.gateByte x z) (h : After E t x) : After E t y :=
  ⟨h.1.of (ks _ hA.1) ms, (ks _ hA.2.1).trans h.2.1, (ks _ hA.2.2.1).trans h.2.2.1,
    (ks _ hA.2.2.2).trans h.2.2.2.1, h.2.2.2.2⟩

theorem OkPreL.of {E : Env} {x y : KernelState} {A : List X86.Syntax.Reg}
    (ks : ∀ r, r ∉ A → y.regValue r = x.regValue r)
    (hA : X86.Syntax.Reg.rsp ∉ A ∧ X86.Syntax.Reg.rdi ∉ A ∧ X86.Syntax.Reg.r14 ∉ A ∧
      X86.Syntax.Reg.rbx ∉ A ∧ X86.Syntax.Reg.rax ∉ A)
    (ms : ∀ z, Control.gateByte y z = Control.gateByte x z) (h : OkPreL E x) : OkPreL E y :=
  ⟨h.1.of (ks _ hA.1) ms, (ks _ hA.2.1).trans h.2.1, (ks _ hA.2.2.1).trans h.2.2.1,
    h.2.2.2.of (ks _ hA.2.2.2.1) (ks _ hA.2.2.2.2) ms⟩

/-- PID 1 stays selected over an ordinary step. -/
theorem selected_of_row {x y : KernelState} (row : Pid1Phase.RunRow x y) (sel : Control.selected x) :
    Control.selected y :=
  ⟨row.current ▸ sel.1, row.task ▸ sel.2⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
