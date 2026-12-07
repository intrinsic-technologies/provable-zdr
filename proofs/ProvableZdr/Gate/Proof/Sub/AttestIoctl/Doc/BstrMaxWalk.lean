import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrMaxCore
import ProvableZdr.Gate.Census.Rows.F406310
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr

/-! # `Dec::bstr_max` (`0x406310`), one instruction at a time

The activation entered from `gate_phase`'s CALL `0x40304d` (state `E.a`, `rsp = 0x4479d0`). The
prologue pushes `r14` and `rbx` (`0x4479c0`, `0x4479b8`), drops `rsp` to `0x4479a0` and calls
`head` (`0x406320`) with its output at `0x4479a0` (tag byte), `0x4479a8` (major), `0x4479b0`
(value). Phase 1 (`B1`, up to the inner CALL) keeps memory as at `E.a` outside the push slots;
phase 2 (`B2`, after `head`'s RET) holds `BaseC` (registers, saved slots, and the frame relative
to `E.a`) and the branch facts. `Ok` path: `0x406332`–`0x406346`, `0x406360`–`0x40639b`. `Err`
paths join at `0x406351` (`[o] = 0`). The panic `0x40639c` is never reached: the `jb`/`ja` at
`0x40637f`/`0x406384` cannot fire once `p + v ≤ len`.

Facts are byte-level (`AttestWord`, `DecB`), so every edge that keeps the bytes keeps them. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables attest_jcc8_step condHolds_2 condHolds_5 condHolds_7)

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-! ### The activation -/

/-- The CALL state `a` and the arguments: output `o`, `Dec` at `d`, reply `raw` at `b`, `pos`. -/
structure Env where
  a : KernelState
  o : Nat
  d : Nat
  b : Nat
  raw : ByteArray
  pos : Nat

/-- What the CALL gives: the fixed stack, the objects above it inside the BSS, pairwise apart. -/
structure Env.Ok (E : Env) : Prop where
  rsp : E.a.regValue .rsp = 0x4479d0
  oLo : 0x4479d0 ≤ E.o
  oHi : E.o + 0x10 ≤ 0x554728
  dLo : 0x4479d0 ≤ E.d
  dHi : E.d + 0x20 ≤ 0x554728
  bLo : 0x4479d0 ≤ E.b
  bHi : E.b + E.raw.size ≤ 0x554728
  od : E.o + 0x10 ≤ E.d ∨ E.d + 0x20 ≤ E.o
  bo : E.b + E.raw.size ≤ E.o ∨ E.o + 0x10 ≤ E.b
  bd : E.b + E.raw.size ≤ E.d ∨ E.d + 0x20 ≤ E.b
  pos : E.pos ≤ E.raw.size

/-! ### Byte-level facts -/

/-- `raw` at `b`, byte by byte. -/
def Bs (s : KernelState) (b : Nat) (raw : ByteArray) : Prop :=
  ∀ j (hj : j < raw.size), Control.gateByte s (b + j) = some (raw.data[j]'hj)

/-- `DecAt` byte by byte. -/
def DecB (E : Env) (s : KernelState) (p : Nat) : Prop :=
  AttestWord s E.d (BitVec.ofNat 64 E.b) ∧ AttestWord s (E.d + 8) (BitVec.ofNat 64 E.raw.size) ∧
    AttestWord s (E.d + 0x10) (BitVec.ofNat 64 p) ∧ Control.gateByte s (E.d + 0x18) = some 0 ∧
    Bs s E.b E.raw

/-- `rbp r12 r13 r15`: never written by `bstr_max`, kept by `head`. -/
def Kp (a s : KernelState) : Prop :=
  s.regValue .rbp = a.regValue .rbp ∧ s.regValue .r12 = a.regValue .r12 ∧
    s.regValue .r13 = a.regValue .r13 ∧ s.regValue .r15 = a.regValue .r15

/-- Memory as at the CALL except the stack `[lo, 0x4479d0)`. -/
def MemA (a s : KernelState) (lo : Nat) : Prop :=
  ∀ x, (x < lo ∨ 0x4479d0 ≤ x) → Control.gateByte s x = Control.gateByte a x

/-- The saved `r14` and `rbx`. -/
def Slots (a s : KernelState) : Prop :=
  AttestWord s 0x4479c0 (a.regValue .r14) ∧ AttestWord s 0x4479b8 (a.regValue .rbx)

/-- The frame relative to the CALL state: the output, `Dec.pos`, and `[0x4469d0, 0x4479d0)`. -/
def FrameB (E : Env) (s : KernelState) : Prop :=
  ∀ x, ¬ (E.o ≤ x ∧ x < E.o + 0x10) → ¬ (E.d + 0x10 ≤ x ∧ x < E.d + 0x18) →
    ¬ (0x4469d0 ≤ x ∧ x < 0x4479d0) → Control.gateByte s x = Control.gateByte E.a x

/-- The registers and memory after `head` returned. -/
def BaseC (E : Env) (s : KernelState) : Prop :=
  s.regValue .rsp = 0x4479a0 ∧ s.regValue .rbx = BitVec.ofNat 64 E.o ∧
    s.regValue .r14 = BitVec.ofNat 64 E.d ∧ Slots E.a s ∧ FrameB E s

/-- A byte-string head of value `v` ending at `p`, the value in `head`'s output. -/
def OkCore (E : Env) (s : KernelState) (v p : Nat) : Prop :=
  AttestWord s 0x4479b0 (BitVec.ofNat 64 v) ∧ DecB E s p ∧ CborHead E.raw E.pos 2 = some (v, p)

/-- `head`'s `Ok`, at its output `0x4479a0`. -/
def OkHead (E : Env) (s : KernelState) : Prop :=
  Control.gateByte s 0x4479a0 = some 0 ∧ ∃ m : UInt8, Control.gateByte s 0x4479a8 = some m ∧
    (m.toNat = 2 → ∃ v p, OkCore E s v p)

def HeadOut (E : Env) (s : KernelState) : Prop :=
  OkHead E s ∨ Control.gateByte s 0x4479a0 = some 1

/-- The head without the output word. -/
def OkD (E : Env) (s : KernelState) (v p : Nat) : Prop :=
  DecB E s p ∧ CborHead E.raw E.pos 2 = some (v, p)

/-- The `Ok` path from `0x406360`. -/
def Mid (E : Env) (s : KernelState) (v p : Nat) : Prop :=
  BaseC E s ∧ OkD E s v p ∧ s.regValue .rax = BitVec.ofNat 64 v ∧ v ≤ 0x3000

/-- After the `pos` store. -/
def OkLate (E : Env) (s : KernelState) (v p : Nat) : Prop :=
  CborHead E.raw E.pos 2 = some (v, p) ∧ v ≤ 0x3000 ∧ p + v ≤ E.raw.size ∧ DecB E s (p + v)

/-- The `Ok` result. -/
def OkDone (E : Env) (s : KernelState) : Prop :=
  ∃ v p, OkLate E s v p ∧ AttestWord s E.o (BitVec.ofNat 64 (E.b + p)) ∧
    AttestWord s (E.o + 8) (BitVec.ofNat 64 v)

abbrev fl (s : KernelState) : StatusFlags := StatusFlags.ofRFLAGS s.RFLAGS

/-! ### Positions -/

/-- Before the inner CALL. -/
inductive B1 where
  | p310 | p312 | p313 | p317 | p31a | p31d | p320
  deriving DecidableEq

def B1.pc : B1 → BitVec 64
  | .p310 => 0x406310 | .p312 => 0x406312 | .p313 => 0x406313 | .p317 => 0x406317
  | .p31a => 0x40631a | .p31d => 0x40631d | .p320 => 0x406320

def B1.facts (E : Env) : B1 → KernelState → Prop
  | .p310, s => s.regValue .rsp = 0x4479c8 ∧ s.regValue .rdi = BitVec.ofNat 64 E.o ∧
      s.regValue .rsi = BitVec.ofNat 64 E.d ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      s.regValue .r14 = E.a.regValue .r14 ∧ MemA E.a s 0x4479c8
  | .p312, s => s.regValue .rsp = 0x4479c0 ∧ s.regValue .rdi = BitVec.ofNat 64 E.o ∧
      s.regValue .rsi = BitVec.ofNat 64 E.d ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      MemA E.a s 0x4479c0 ∧ AttestWord s 0x4479c0 (E.a.regValue .r14)
  | .p313, s => s.regValue .rsp = 0x4479b8 ∧ s.regValue .rdi = BitVec.ofNat 64 E.o ∧
      s.regValue .rsi = BitVec.ofNat 64 E.d ∧ MemA E.a s 0x4479b8 ∧ Slots E.a s
  | .p317, s => s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = BitVec.ofNat 64 E.o ∧
      s.regValue .rsi = BitVec.ofNat 64 E.d ∧ MemA E.a s 0x4479b8 ∧ Slots E.a s
  | .p31a, s => s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = BitVec.ofNat 64 E.o ∧
      s.regValue .rsi = BitVec.ofNat 64 E.d ∧ s.regValue .r14 = BitVec.ofNat 64 E.d ∧
      MemA E.a s 0x4479b8 ∧ Slots E.a s
  | .p31d, s => s.regValue .rsp = 0x4479a0 ∧ s.regValue .rsi = BitVec.ofNat 64 E.d ∧
      s.regValue .r14 = BitVec.ofNat 64 E.d ∧ s.regValue .rbx = BitVec.ofNat 64 E.o ∧
      MemA E.a s 0x4479b8 ∧ Slots E.a s
  | .p320, s => s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x4479a0 ∧
      s.regValue .rsi = BitVec.ofNat 64 E.d ∧ s.regValue .r14 = BitVec.ofNat 64 E.d ∧
      s.regValue .rbx = BitVec.ofNat 64 E.o ∧ MemA E.a s 0x4479b8 ∧ Slots E.a s

def B1.holds (E : Env) (p : B1) (s : KernelState) : Prop :=
  s.RIP = p.pc ∧ Kp E.a s ∧ p.facts E s

/-- After `head` returned. -/
inductive B2 where
  | p325 | p329 | p32b | p330 | p332 | p334 | p339 | p33b | p340 | p346
  | p348 | p34c | p34e | p351 | p358 | p35c | p35d | p35f
  | p360 | p364 | p368 | p36b | p36e | p371 | p373 | p377
  | p379 | p37c | p37f | p381 | p384 | p386 | p389 | p38d | p390 | p394 | p398 | p399 | p39b
  deriving DecidableEq

def B2.pc : B2 → BitVec 64
  | .p325 => 0x406325 | .p329 => 0x406329 | .p32b => 0x40632b | .p330 => 0x406330
  | .p332 => 0x406332 | .p334 => 0x406334 | .p339 => 0x406339 | .p33b => 0x40633b
  | .p340 => 0x406340 | .p346 => 0x406346 | .p348 => 0x406348 | .p34c => 0x40634c
  | .p34e => 0x40634e | .p351 => 0x406351 | .p358 => 0x406358 | .p35c => 0x40635c
  | .p35d => 0x40635d | .p35f => 0x40635f | .p360 => 0x406360 | .p364 => 0x406364
  | .p368 => 0x406368 | .p36b => 0x40636b | .p36e => 0x40636e | .p371 => 0x406371
  | .p373 => 0x406373 | .p377 => 0x406377 | .p379 => 0x406379 | .p37c => 0x40637c
  | .p37f => 0x40637f | .p381 => 0x406381 | .p384 => 0x406384 | .p386 => 0x406386
  | .p389 => 0x406389 | .p38d => 0x40638d | .p390 => 0x406390 | .p394 => 0x406394
  | .p398 => 0x406398 | .p399 => 0x406399 | .p39b => 0x40639b

def B2.facts (E : Env) : B2 → KernelState → Prop
  | .p325, s => BaseC E s ∧ HeadOut E s
  | .p329, s => BaseC E s ∧ ((Control.gateByte s 0x4479a0 = some 1 ∧ (fl s).ZF = true) ∨
      (OkHead E s ∧ (fl s).ZF = false))
  | .p32b, s => BaseC E s
  | .p330, s => BaseC E s
  | .p332, s => BaseC E s ∧ OkHead E s
  | .p334, s => BaseC E s ∧ OkHead E s
  | .p339, s => BaseC E s ∧ ((fl s).ZF = true → ∃ v p, OkCore E s v p)
  | .p33b, s => BaseC E s ∧ ∃ v p, OkCore E s v p
  | .p340, s => BaseC E s ∧ ∃ v p, OkD E s v p ∧ s.regValue .rax = BitVec.ofNat 64 v
  | .p346, s => BaseC E s ∧ ∃ v p, OkD E s v p ∧ s.regValue .rax = BitVec.ofNat 64 v ∧
      (condHolds 6 (fl s) = true ↔ v ≤ 0x3000)
  | .p348, s => BaseC E s
  | .p34c, s => BaseC E s
  | .p34e, s => BaseC E s
  | .p351, s => BaseC E s
  | .p358, s => BaseC E s ∧ AttestWord s E.o 0
  | .p35c, s => s.regValue .rsp = 0x4479b8 ∧ Slots E.a s ∧ FrameB E s ∧ AttestWord s E.o 0
  | .p35d, s => s.regValue .rsp = 0x4479c0 ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      AttestWord s 0x4479c0 (E.a.regValue .r14) ∧ FrameB E s ∧ AttestWord s E.o 0
  | .p35f, s => s.regValue .rsp = 0x4479c8 ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      s.regValue .r14 = E.a.regValue .r14 ∧ FrameB E s ∧ AttestWord s E.o 0
  | .p360, s => ∃ v p, Mid E s v p
  | .p364, s => ∃ v p, Mid E s v p ∧ s.regValue .rdx = BitVec.ofNat 64 E.raw.size
  | .p368, s => ∃ v p, Mid E s v p ∧ s.regValue .rdx = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 p
  | .p36b, s => ∃ v p, Mid E s v p ∧ s.regValue .rdx = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 p ∧ s.regValue .rcx = BitVec.ofNat 64 E.raw.size
  | .p36e, s => ∃ v p, Mid E s v p ∧ s.regValue .rdx = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 p ∧ s.regValue .rcx = BitVec.ofNat 64 (E.raw.size - p)
  | .p371, s => ∃ v p, Mid E s v p ∧ s.regValue .rdx = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 p ∧ (condHolds 6 (fl s) = true ↔ p + v ≤ E.raw.size)
  | .p373, s => BaseC E s
  | .p377, s => BaseC E s
  | .p379, s => ∃ v p, Mid E s v p ∧ s.regValue .rdx = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 p ∧ p + v ≤ E.raw.size
  | .p37c, s => ∃ v p, Mid E s v p ∧ s.regValue .rdx = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 p ∧ p + v ≤ E.raw.size ∧
      s.regValue .rsi = BitVec.ofNat 64 p
  | .p37f, s => ∃ v p, Mid E s v p ∧ s.regValue .rdx = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 p ∧ p + v ≤ E.raw.size ∧
      s.regValue .rsi = BitVec.ofNat 64 (p + v) ∧ (fl s).CF = false
  | .p381, s => ∃ v p, Mid E s v p ∧ s.regValue .rdx = BitVec.ofNat 64 E.raw.size ∧
      s.regValue .rdi = BitVec.ofNat 64 p ∧ p + v ≤ E.raw.size ∧
      s.regValue .rsi = BitVec.ofNat 64 (p + v)
  | .p384, s => ∃ v p, Mid E s v p ∧ s.regValue .rdi = BitVec.ofNat 64 p ∧ p + v ≤ E.raw.size ∧
      s.regValue .rsi = BitVec.ofNat 64 (p + v) ∧ condHolds 7 (fl s) = false
  | .p386, s => ∃ v p, Mid E s v p ∧ s.regValue .rdi = BitVec.ofNat 64 p ∧ p + v ≤ E.raw.size ∧
      s.regValue .rsi = BitVec.ofNat 64 (p + v)
  | .p389, s => ∃ v p, Mid E s v p ∧ s.regValue .rdi = BitVec.ofNat 64 (E.b + p) ∧
      p + v ≤ E.raw.size ∧ s.regValue .rsi = BitVec.ofNat 64 (p + v)
  | .p38d, s => BaseC E s ∧ ∃ v p, OkLate E s v p ∧ s.regValue .rax = BitVec.ofNat 64 v ∧
      s.regValue .rdi = BitVec.ofNat 64 (E.b + p)
  | .p390, s => BaseC E s ∧ ∃ v p, OkLate E s v p ∧ s.regValue .rax = BitVec.ofNat 64 v ∧
      AttestWord s E.o (BitVec.ofNat 64 (E.b + p))
  | .p394, s => BaseC E s ∧ OkDone E s
  | .p398, s => s.regValue .rsp = 0x4479b8 ∧ Slots E.a s ∧ FrameB E s ∧ OkDone E s
  | .p399, s => s.regValue .rsp = 0x4479c0 ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      AttestWord s 0x4479c0 (E.a.regValue .r14) ∧ FrameB E s ∧ OkDone E s
  | .p39b, s => s.regValue .rsp = 0x4479c8 ∧ s.regValue .rbx = E.a.regValue .rbx ∧
      s.regValue .r14 = E.a.regValue .r14 ∧ FrameB E s ∧ OkDone E s

def B2.holds (E : Env) (p : B2) (s : KernelState) : Prop :=
  s.RIP = p.pc ∧ Kp E.a s ∧ p.facts E s

/-! ### Transfer -/

/-- Every fact is read from `RIP`, registers, flags and bytes. -/
theorem B1.holds_congr {E : Env} {p : B1} {x y : KernelState} (rip : y.RIP = x.RIP)
    (rg : ∀ r : Syntax.Reg, y.regValue r = x.regValue r)
    (gb : ∀ z, Control.gateByte y z = Control.gateByte x z) (hx : p.holds E x) : p.holds E y := by
  cases p <;>
    simpa only [B1.holds, B1.facts, Kp, MemA, Slots, AttestWord, rip, rg, gb] using hx

theorem B2.holds_congr {E : Env} {p : B2} {x y : KernelState} (rip : y.RIP = x.RIP)
    (rg : ∀ r : Syntax.Reg, y.regValue r = x.regValue r) (flg : y.RFLAGS = x.RFLAGS)
    (gb : ∀ z, Control.gateByte y z = Control.gateByte x z) (hx : p.holds E x) : p.holds E y := by
  cases p <;>
    simpa only [B2.holds, B2.facts, Kp, BaseC, Slots, FrameB, OkHead, HeadOut, OkCore, OkD, Mid,
      OkLate, OkDone, DecB, Bs, AttestWord, fl, rip, rg, flg, gb] using hx

theorem Kp.of_agree {a s u : KernelState} {cs : List Component} (ag : AgreesExcept cs s u)
    (k : Kp a s) (h5 : Component.reg 5 ∉ cs) (h12 : Component.reg 12 ∉ cs)
    (h13 : Component.reg 13 ∉ cs) (h15 : Component.reg 15 ∉ cs) : Kp a u :=
  ⟨(show u.regValue .rbp = s.regValue .rbp from ag.agree _ h5 rfl).trans k.1,
   (show u.regValue .r12 = s.regValue .r12 from ag.agree _ h12 rfl).trans k.2.1,
   (show u.regValue .r13 = s.regValue .r13 from ag.agree _ h13 rfl).trans k.2.2.1,
   (show u.regValue .r15 = s.regValue .r15 from ag.agree _ h15 rfl).trans k.2.2.2⟩

theorem Kp.of_gpr {a s u : KernelState} (g : u.GPR = s.GPR) (k : Kp a s) : Kp a u :=
  ⟨(reg_of_gpr g _).trans k.1, (reg_of_gpr g _).trans k.2.1, (reg_of_gpr g _).trans k.2.2.1,
    (reg_of_gpr g _).trans k.2.2.2⟩

/-- The output word or `Dec.pos`: where `bstr_max` writes. -/
def Writable (E : Env) (A k : Nat) : Prop :=
  (E.o ≤ A ∧ A + k ≤ E.o + 0x10) ∨ (E.d + 0x10 ≤ A ∧ A + k ≤ E.d + 0x18)

theorem BaseC.of {E : Env} {x y : KernelState} (ok : E.Ok) (bc : BaseC E x)
    (rsp : y.regValue .rsp = x.regValue .rsp) (rbx : y.regValue .rbx = x.regValue .rbx)
    (r14 : y.regValue .r14 = x.regValue .r14) {A k : Nat} (w : Writable E A k)
    (gb : ∀ z, (z < A ∨ A + k ≤ z) → Control.gateByte y z = Control.gateByte x z) : BaseC E y := by
  obtain ⟨sp, bx, r, ⟨s14, sbx⟩, fr⟩ := bc
  have lo : 0x4479d0 ≤ A := by have := ok.oLo; have := ok.dLo; rcases w with w | w <;> omega
  refine ⟨rsp.trans sp, rbx.trans bx, r14.trans r, ⟨fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · exact (gb _ (.inl (by omega))).trans (s14 j hj)
  · exact (gb _ (.inl (by omega))).trans (sbx j hj)
  · intro z h1 h2 h3
    by_cases hz : z < A ∨ A + k ≤ z
    · exact (gb z hz).trans (fr z h1 h2 h3)
    · rcases w with w | w <;> omega

theorem BaseC.same {E : Env} {x y : KernelState} (bc : BaseC E x)
    (rsp : y.regValue .rsp = x.regValue .rsp) (rbx : y.regValue .rbx = x.regValue .rbx)
    (r14 : y.regValue .r14 = x.regValue .r14)
    (gb : ∀ z, Control.gateByte y z = Control.gateByte x z) : BaseC E y := by
  obtain ⟨sp, bx, r, ⟨s14, sbx⟩, fr⟩ := bc
  exact ⟨rsp.trans sp, rbx.trans bx, r14.trans r, ⟨fun j hj => (gb _).trans (s14 j hj),
    fun j hj => (gb _).trans (sbx j hj)⟩, fun z h1 h2 h3 => (gb z).trans (fr z h1 h2 h3)⟩

theorem AttestWord.out {x y : KernelState} {a : Nat} {v : BitVec 64} {A k : Nat}
    (gb : ∀ z, (z < A ∨ A + k ≤ z) → Control.gateByte y z = Control.gateByte x z)
    (apart : a + 8 ≤ A ∨ A + k ≤ a) (w : AttestWord x a v) : AttestWord y a v :=
  fun j hj => (gb _ (by omega)).trans (w j hj)

theorem AttestWord.same {x y : KernelState} {a : Nat} {v : BitVec 64}
    (gb : ∀ z, Control.gateByte y z = Control.gateByte x z) (w : AttestWord x a v) :
    AttestWord y a v :=
  fun j hj => (gb _).trans (w j hj)

theorem DecB.out {E : Env} {x y : KernelState} {p : Nat} {A k : Nat}
    (gb : ∀ z, (z < A ∨ A + k ≤ z) → Control.gateByte y z = Control.gateByte x z)
    (apD : E.d + 0x20 ≤ A ∨ A + k ≤ E.d) (apB : E.b + E.raw.size ≤ A ∨ A + k ≤ E.b)
    (dc : DecB E x p) : DecB E y p := by
  obtain ⟨w0, w8, w10, b18, bs⟩ := dc
  exact ⟨AttestWord.out gb (by omega) w0, AttestWord.out gb (by omega) w8,
    AttestWord.out gb (by omega) w10,
    (gb _ (by omega)).trans b18, fun j hj => (gb _ (by omega)).trans (bs j hj)⟩

theorem DecB.same {E : Env} {x y : KernelState} {p : Nat}
    (gb : ∀ z, Control.gateByte y z = Control.gateByte x z) (dc : DecB E x p) : DecB E y p := by
  obtain ⟨w0, w8, w10, b18, bs⟩ := dc
  exact ⟨AttestWord.same gb w0, AttestWord.same gb w8, AttestWord.same gb w10, (gb _).trans b18, fun j hj => (gb _).trans (bs j hj)⟩

theorem OkHead.same {E : Env} {x y : KernelState}
    (gb : ∀ z, Control.gateByte y z = Control.gateByte x z) (ok : OkHead E x) : OkHead E y := by
  obtain ⟨t0, m, hm, core⟩ := ok
  refine ⟨(gb _).trans t0, m, (gb _).trans hm, fun two => ?_⟩
  obtain ⟨v, p, wv, dc, hd⟩ := core two
  exact ⟨v, p, AttestWord.same gb wv, dc.same gb, hd⟩

theorem OkDone.same {E : Env} {x y : KernelState}
    (gb : ∀ z, Control.gateByte y z = Control.gateByte x z) (d : OkDone E x) : OkDone E y := by
  obtain ⟨v, p, ⟨hd, vle, le, dc⟩, wo, w8⟩ := d
  exact ⟨v, p, ⟨hd, vle, le, dc.same gb⟩, AttestWord.same gb wo, AttestWord.same gb w8⟩

/-- `Mid` across a step that keeps every byte and `rsp rbx r14 rax`. -/
theorem Mid.same {E : Env} {x y : KernelState} {v p : Nat} (md : Mid E x v p)
    (rsp : y.regValue .rsp = x.regValue .rsp) (rbx : y.regValue .rbx = x.regValue .rbx)
    (r14 : y.regValue .r14 = x.regValue .r14) (rax : y.regValue .rax = x.regValue .rax)
    (gb : ∀ z, Control.gateByte y z = Control.gateByte x z) : Mid E y v p :=
  ⟨md.1.same rsp rbx r14 gb, ⟨md.2.1.1.same gb, md.2.1.2⟩, rax.trans md.2.2.1, md.2.2.2⟩

/-! ### Loads and stores -/

theorem load64 {h s} (m : Control.MachineControl h s) (on : Control.selected s) {A : BitVec 64}
    {a : Nat} (hA : A.toNat = a) {v : BitVec 64} (w : AttestWord s a v) (lo : 0x408000 ≤ a)
    (hi : a + 8 ≤ 0x554728) : memLoad s.external A 64 = v := by
  subst hA; exact AttestWord.memLoad_eq m on w lo hi

theorem stored64 {h s} (m : Control.MachineControl h s) (on : Control.selected s) {A : BitVec 64}
    {a : Nat} (hA : A.toNat = a) {v : BitVec 64} (rd : memLoad s.external A 64 = v)
    (lo : 0x408000 ≤ a) (hi : a + 8 ≤ 0x554728) : AttestWord s a v := by
  subst hA; exact AttestWord.of_memLoad m on rd lo hi

theorem load8 {h s} (m : Control.MachineControl h s) (on : Control.selected s) {A : BitVec 64}
    {a : Nat} (hA : A.toNat = a) {v : UInt8} (g : Control.gateByte s a = some v)
    (lo : 0x408000 ≤ a) (hi : a < 0x554728) : memLoad s.external A 8 = v.toBitVec := by
  subst hA
  have byte := Receive.weights_bss_word_byte m on A (memLoad s.external A 8) rfl 0 (by decide)
    (by omega) (by omega)
  rw [Nat.add_zero, g] at byte
  have e : storedByte (memLoad s.external A 8) 0 = v := (Option.some.inj byte).symm
  apply storedByte_injective (n := 8) rfl
  intro j hj
  have j0 : j = 0 := by omega
  subst j0
  rw [e]
  apply UInt8.toNat_inj.mp
  simp [storedByte]

theorem writeBytes_in {n : Nat} {addr : BitVec 64} {v : BitVec n} {A : Nat}
    (eq : addr.toNat = A) (room : A + n / 8 ≤ 2 ^ 64)
    (w : Nat × UInt8) (hw : w ∈ writeBytes ⟨(Operand.mem addr : Operand n), v⟩) :
    A ≤ w.1 ∧ w.1 < A + n / 8 := by
  simp only [writeBytes, List.mem_map, List.mem_range] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  have hadd : (addr + BitVec.ofNat 64 k).toNat = A + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, eq, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [hadd]
  omega

/-- The bytes outside one store are kept. -/
theorem kept_store {x y : KernelState} {n : Nat} {A : BitVec 64} {v : BitVec n} {a : Nat}
    (hA : A.toNat = a) (room : a + n / 8 ≤ 2 ^ 64)
    (kept : ∀ z, (∀ w ∈ writeBytes ⟨(Operand.mem A : Operand n), v⟩ ++ [], w.1 ≠ z) →
      Control.gateByte y z = Control.gateByte x z) :
    ∀ z, (z < a ∨ a + n / 8 ≤ z) → Control.gateByte y z = Control.gateByte x z := by
  intro z hz
  apply kept z
  intro w hw
  rw [List.append_nil] at hw
  have := writeBytes_in hA room w hw
  omega

/-- The bytes outside one push are kept. -/
theorem kept_push {x y : KernelState} {A : BitVec 64} {v1 v2 : BitVec 64} {a : Nat}
    (hA : A.toNat = a) (room : a + 8 ≤ 2 ^ 64)
    (kept : ∀ z, (∀ w ∈ writeBytes ⟨(Operand.reg 4 : Operand 64), v1⟩ ++
        (writeBytes ⟨(Operand.mem A : Operand 64), v2⟩ ++ []), w.1 ≠ z) →
      Control.gateByte y z = Control.gateByte x z) :
    ∀ z, (z < a ∨ a + 8 ≤ z) → Control.gateByte y z = Control.gateByte x z := by
  intro z hz
  apply kept z
  intro w hw
  simp only [List.append_nil, List.mem_append] at hw
  rcases hw with hw | hw
  · simp [writeBytes] at hw
  · have := writeBytes_in (n := 64) hA room w hw
    omega

theorem condHolds_6 (f : StatusFlags) : condHolds 6 f = (f.CF || f.ZF) := by
  cases f; rfl

theorem toNat_lit_add {x : BitVec 64} {X k : Nat} (hx : x = BitVec.ofNat 64 X) (h : X + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = X + k := by
  subst hx
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : X < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  exact Nat.mod_eq_of_lt h

theorem ofNat_toNat' {X : Nat} (h : X < 2 ^ 64) : (BitVec.ofNat 64 X).toNat = X := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem ofNat_add' {X Y : Nat} : BitVec.ofNat 64 X + BitVec.ofNat 64 Y = BitVec.ofNat 64 (X + Y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

theorem ofNat_sub' {X Y : Nat} (le : Y ≤ X) (lt : X < 2 ^ 64) :
    BitVec.ofNat 64 X - BitVec.ofNat 64 Y = BitVec.ofNat 64 (X - Y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (by omega : Y < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : X - Y < 2 ^ 64)]
  omega

theorem add_cf_false {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (addSpec a b).2.CF = false := by
  simp only [addSpec, BitVec.toNat_add, Nat.mod_eq_of_lt h, ne_eq, not_true_eq_false,
    decide_false]

/-! ### The jumps -/

/-- `u.regValue r = s.regValue r` from an effect that does not write `reg n`. -/
local macro "rk% " eff:term:max n:num : term =>
  `((($eff).agrees.agree (.reg $n) (of_decide_eq_true rfl) rfl))

local macro "kp% " eff:term:max k:term:max : term =>
  `(Kp.of_agree ($eff).agrees $k (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl))

/-! ### Phase 1 -/

section Steps
variable {E : Env} {h g : List Edge} {x y : KernelState} {i : StepInputs} {es : List Event}
  (ok : E.Ok) (m : Control.MachineControl h x) (on : Control.selected x)
  (my : Control.MachineControl g y) (step : Engine.step P x (.run i) = .next y es)
include ok m on my step
set_option linter.unusedSectionVars false

theorem s310 (src : B1.p310.holds E x) : KernelTables x y ∧ B1.p312.holds E y := by
  obtain ⟨pc, kp, rsp, rdi, rsi, rbx, r14, mem⟩ := src
  obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406310.row406310 m on pc step
  have pa : pushAddr x = 0x4479c0 := by
    unfold pushAddr; rw [show stackPtr x = x.regValue .rsp from rfl, rsp]; rfl
  have wsp : y.regValue .rsp = pushAddr x := eff.writes.1
  have wmem : memLoad y.external (pushAddr x) 64 = x.regValue .r14 := eff.writes.2
  have out := kept_push (A := pushAddr x) (v1 := pushAddr x) (v2 := x.regValue .r14) (a := 0x4479c0)
    (by rw [pa]; rfl) (by decide) kept
  rw [pa] at wsp wmem
  refine ⟨tbl, eff.rip, kp% eff kp, wsp, (show y.regValue .rdi = x.regValue .rdi from rk% eff 7).trans rdi,
    (show y.regValue .rsi = x.regValue .rsi from rk% eff 6).trans rsi,
    (show y.regValue .rbx = x.regValue .rbx from rk% eff 3).trans rbx, fun z hz => ?_, ?_⟩
  · rcases hz with hz | hz
    · exact (out z (.inl hz)).trans (mem z (.inl (by omega)))
    · exact (out z (.inr (by omega))).trans (mem z (.inr hz))
  · rw [← r14]
    exact AttestWord.of_memLoad my (selected_of_tables tbl on) wmem (by decide) (by decide)

theorem s312 (src : B1.p312.holds E x) : KernelTables x y ∧ B1.p313.holds E y := by
  obtain ⟨pc, kp, rsp, rdi, rsi, rbx, mem, w14⟩ := src
  obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406310.row406312 m on pc step
  have pa : pushAddr x = 0x4479b8 := by
    unfold pushAddr; rw [show stackPtr x = x.regValue .rsp from rfl, rsp]; rfl
  have wsp : y.regValue .rsp = pushAddr x := eff.writes.1
  have wmem : memLoad y.external (pushAddr x) 64 = x.regValue .rbx := eff.writes.2
  have out := kept_push (A := pushAddr x) (v1 := pushAddr x) (v2 := x.regValue .rbx) (a := 0x4479b8)
    (by rw [pa]; rfl) (by decide) kept
  rw [pa] at wsp wmem
  refine ⟨tbl, eff.rip, kp% eff kp, wsp, (show y.regValue .rdi = x.regValue .rdi from rk% eff 7).trans rdi,
    (show y.regValue .rsi = x.regValue .rsi from rk% eff 6).trans rsi, fun z hz => ?_,
    fun j hj => (out _ (.inr (by omega))).trans (w14 j hj), ?_⟩
  · rcases hz with hz | hz
    · exact (out z (.inl hz)).trans (mem z (.inl (by omega)))
    · exact (out z (.inr (by omega))).trans (mem z (.inr hz))
  · rw [← rbx]
    exact AttestWord.of_memLoad my (selected_of_tables tbl on) wmem (by decide) (by decide)

theorem s313 (src : B1.p313.holds E x) : KernelTables x y ∧ B1.p317.holds E y := by
  obtain ⟨pc, kp, rsp, rdi, rsi, mem, sl⟩ := src
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406313 m on pc step rfl
  have w : y.regValue .rsp = x.regValue .rsp - 0x18 := eff.writes
  exact ⟨tbl, eff.rip, kp% eff kp, by rw [w, rsp]; rfl,
    (show y.regValue .rdi = x.regValue .rdi from rk% eff 7).trans rdi,
    (show y.regValue .rsi = x.regValue .rsi from rk% eff 6).trans rsi,
    fun z hz => (same z).trans (mem z hz), AttestWord.same same sl.1, AttestWord.same same sl.2⟩

theorem s317 (src : B1.p317.holds E x) : KernelTables x y ∧ B1.p31a.holds E y := by
  obtain ⟨pc, kp, rsp, rdi, rsi, mem, sl⟩ := src
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406317 m on pc step rfl
  have w : y.regValue .r14 = x.regValue .rsi := eff.writes
  exact ⟨tbl, eff.rip, kp% eff kp, (show y.regValue .rsp = x.regValue .rsp from rk% eff 4).trans rsp,
    (show y.regValue .rdi = x.regValue .rdi from rk% eff 7).trans rdi,
    (show y.regValue .rsi = x.regValue .rsi from rk% eff 6).trans rsi, w.trans rsi,
    fun z hz => (same z).trans (mem z hz), AttestWord.same same sl.1, AttestWord.same same sl.2⟩

theorem s31a (src : B1.p31a.holds E x) : KernelTables x y ∧ B1.p31d.holds E y := by
  obtain ⟨pc, kp, rsp, rdi, rsi, r14, mem, sl⟩ := src
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row40631a m on pc step rfl
  have w : y.regValue .rbx = x.regValue .rdi := eff.writes
  exact ⟨tbl, eff.rip, kp% eff kp, (show y.regValue .rsp = x.regValue .rsp from rk% eff 4).trans rsp,
    (show y.regValue .rsi = x.regValue .rsi from rk% eff 6).trans rsi,
    (show y.regValue .r14 = x.regValue .r14 from rk% eff 14).trans r14, w.trans rdi,
    fun z hz => (same z).trans (mem z hz), AttestWord.same same sl.1, AttestWord.same same sl.2⟩

theorem s31d (src : B1.p31d.holds E x) : KernelTables x y ∧ B1.p320.holds E y := by
  obtain ⟨pc, kp, rsp, rsi, r14, rbx, mem, sl⟩ := src
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row40631d m on pc step rfl
  have w : y.regValue .rdi = x.regValue .rsp := eff.writes
  exact ⟨tbl, eff.rip, kp% eff kp, (show y.regValue .rsp = x.regValue .rsp from rk% eff 4).trans rsp,
    w.trans rsp, (show y.regValue .rsi = x.regValue .rsi from rk% eff 6).trans rsi,
    (show y.regValue .r14 = x.regValue .r14 from rk% eff 14).trans r14,
    (show y.regValue .rbx = x.regValue .rbx from rk% eff 3).trans rbx,
    fun z hz => (same z).trans (mem z hz), AttestWord.same same sl.1, AttestWord.same same sl.2⟩

end Steps

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
