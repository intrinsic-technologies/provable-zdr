import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Compose
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrLoop
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrPro
import ProvableZdr.Gate.Proof.Sub.Port.JumpExact

/-! # `Dec::tstr` after `head`: positions

The walk from `head`'s return (`0x406078`) to tstr's RET (`0x4060bd`). `TCtx`: the entry state
`A` (after tstr's CALL), the state `r0` after `head`'s RET, and the arguments. `TFacts`: what the
caller and `head` give (exact `o d`, separation, `head`'s result at `r0`, the push slots).
`Post.holds`: the facts at each position, over `snap`. Bytes are `r0`'s outside `[o, o+0x10)` and
`Dec.pos` (`PM`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open MapMaxDraft (Apart)
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup
open X86 X86Proofs X86.UserProcess X86.Helpers

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-! ### The context -/

structure TCtx where
  A : KernelState
  r0 : KernelState
  o : Nat
  d : Nat
  b : Nat
  raw : ByteArray
  pos : Nat

/-- `head`'s result at `r0`, its output at `0x447998`. -/
def HeadRes (C : TCtx) : Prop :=
  (Control.gateByte C.r0 0x447998 = some 0 ∧ ∃ m : UInt8, ∃ v p,
      Control.gateByte C.r0 0x4479a0 = some m ∧ wordAt C.r0 0x4479a8 v ∧
      DecAt C.r0 C.d C.b C.raw p ∧
      (m.toNat = 2 ∨ m.toNat = 3 ∨ m.toNat = 5 → CborHead C.raw C.pos m.toNat = some (v, p))) ∨
    Control.gateByte C.r0 0x447998 = some 1

structure TFacts (C : TCtx) : Prop where
  o_eq : (C.A.regValue .rdi).toNat = C.o
  d_eq : (C.A.regValue .rsi).toNat = C.d
  o_lo : 0x4479d0 ≤ C.o
  d_lo : 0x4479d0 ≤ C.d
  o_hi : C.o + 0x10 ≤ 0x554728
  d_hi : C.d + 0x20 ≤ 0x554728
  b_hi : C.b + C.raw.size ≤ 0x554728
  od : Apart C.o 0x10 C.d 0x20
  bo : Apart C.b C.raw.size C.o 0x10
  bd : Apart C.b C.raw.size C.d 0x20
  head : HeadRes C
  «slots» : ProSlots C.A (snap C.r0)

def Saved3 (C : TCtx) (σ : Snap) : Prop :=
  σ.reg .r12 = C.A.regValue .r12 ∧ σ.reg .r13 = C.A.regValue .r13 ∧
    σ.reg .r15 = C.A.regValue .r15

/-- The bytes are `r0`'s outside the output and `Dec.pos`. -/
def PM (C : TCtx) (σ : Snap) : Prop :=
  ∀ z, ¬ (C.o ≤ z ∧ z < C.o + 0x10) → ¬ (C.d + 0x10 ≤ z ∧ z < C.d + 0x18) →
    σ.mem z = Control.gateByte C.r0 z

/-- The decoder position still contains the word left by the nested header call. -/
def HeadPos (C : TCtx) (σ : Snap) : Prop :=
  ∀ j < 8, σ.mem (C.d + 0x10 + j) = Control.gateByte C.r0 (C.d + 0x10 + j)

/-- Inside tstr's frame. -/
def PB (C : TCtx) (σ : Snap) : Prop :=
  σ.reg .rsp = 0x447990 ∧ σ.reg .rbx = C.A.regValue .rdi ∧ σ.reg .r14 = C.A.regValue .rsi ∧
    Saved3 C σ ∧ PM C σ

/-- `head` read a text head `(v, p)`. -/
def H3 (C : TCtx) (v p : Nat) : Prop :=
  wordAt C.r0 0x4479a8 v ∧ DecAt C.r0 C.d C.b C.raw p ∧ CborHead C.raw C.pos 3 = some (v, p)

/-- After the header checks: `rax = v`, `rdx = len`, `rdi = p`. -/
def V3 (C : TCtx) (σ : Snap) (v p : Nat) : Prop :=
  H3 C v p ∧ σ.reg .rax = BitVec.ofNat 64 v ∧ σ.reg .rdx = BitVec.ofNat 64 C.raw.size ∧
    σ.reg .rdi = BitVec.ofNat 64 p

/-- In the loop: `rax = v`, `rcx = b + p`, the new `pos`. -/
def LoopW (C : TCtx) (σ : Snap) : Prop :=
  ∃ v p, H3 C v p ∧ p + v ≤ C.raw.size ∧ σ.reg .rax = BitVec.ofNat 64 v ∧
    σ.reg .rcx = BitVec.ofNat 64 (C.b + p) ∧ AW σ.mem (C.d + 0x10) (BitVec.ofNat 64 (p + v))

/-- `Ok` stored but the pointer. -/
def OkW (C : TCtx) (σ : Snap) (v p : Nat) : Prop :=
  H3 C v p ∧ p + v ≤ C.raw.size ∧ AW σ.mem (C.o + 8) (BitVec.ofNat 64 v) ∧
    AW σ.mem (C.d + 0x10) (BitVec.ofNat 64 (p + v))

/-- The result: `Err` (null pointer) or `Ok`. -/
def Res (C : TCtx) (σ : Snap) : Prop :=
  AW σ.mem C.o 0 ∨ ∃ v p, OkW C σ v p ∧ AW σ.mem C.o (BitVec.ofNat 64 (C.b + p))

inductive Post
  | p078 | p07d | p07f | p084 | p086 | p088 | p08d | p08f | p094 | p098 | p09c | p09f | p0a2
  | p0a5 | p0a7 | p0ab | p0ad | p0b0 | p0b2 | p0b5 | p0b9 | p0ba | p0bc | p0bd
  | p0be | p0c1 | p0c4 | p0ca | p0cd | p0d3 | p0d6 | p0da | loop | p28c | p290 | p295 | p299

def Post.holds (C : TCtx) : Post → Snap → Prop
  | .p078, σ => σ.rip = 0x406078 ∧ PB C σ ∧ HeadPos C σ
  | .p07d, σ => σ.rip = 0x40607d ∧ PB C σ ∧ HeadPos C σ ∧
      (σ.flags.ZF = false → Control.gateByte C.r0 0x447998 ≠ some 1)
  | .p07f, σ => σ.rip = 0x40607f ∧ PB C σ
  | .p084, σ => σ.rip = 0x406084 ∧ PB C σ
  | .p086, σ => σ.rip = 0x406086 ∧ PB C σ ∧ HeadPos C σ ∧ Control.gateByte C.r0 0x447998 ≠ some 1
  | .p088, σ => σ.rip = 0x406088 ∧ PB C σ ∧ HeadPos C σ ∧ Control.gateByte C.r0 0x447998 ≠ some 1
  | .p08d, σ => σ.rip = 0x40608d ∧ PB C σ ∧ HeadPos C σ ∧ Control.gateByte C.r0 0x447998 ≠ some 1 ∧
      (σ.flags.ZF = true → Control.gateByte C.r0 0x4479a0 = some 3)
  | .p08f, σ => σ.rip = 0x40608f ∧ PB C σ ∧ HeadPos C σ ∧ ∃ v p, H3 C v p
  | .p094, σ => σ.rip = 0x406094 ∧ PB C σ ∧ HeadPos C σ ∧ ∃ v p, H3 C v p ∧ σ.reg .rax = BitVec.ofNat 64 v
  | .p098, σ => σ.rip = 0x406098 ∧ PB C σ ∧ HeadPos C σ ∧ ∃ v p, H3 C v p ∧ σ.reg .rax = BitVec.ofNat 64 v ∧
      σ.reg .rdx = BitVec.ofNat 64 C.raw.size
  | .p09c, σ => σ.rip = 0x40609c ∧ PB C σ ∧ ∃ v p, V3 C σ v p
  | .p09f, σ => σ.rip = 0x40609f ∧ PB C σ ∧ ∃ v p, V3 C σ v p ∧
      σ.reg .rcx = BitVec.ofNat 64 C.raw.size
  | .p0a2, σ => σ.rip = 0x4060a2 ∧ PB C σ ∧ ∃ v p, V3 C σ v p ∧
      σ.reg .rcx = BitVec.ofNat 64 C.raw.size - BitVec.ofNat 64 p
  | .p0a5, σ => σ.rip = 0x4060a5 ∧ PB C σ ∧ ∃ v p, V3 C σ v p ∧
      ((σ.flags.CF || σ.flags.ZF) = true → p + v ≤ C.raw.size)
  | .p0a7, σ => σ.rip = 0x4060a7 ∧ PB C σ
  | .p0ab, σ => σ.rip = 0x4060ab ∧ PB C σ
  | .p0ad, σ => σ.rip = 0x4060ad ∧ PB C σ
  | .p0b0, σ => σ.rip = 0x4060b0 ∧ PB C σ
  | .p0b2, σ => σ.rip = 0x4060b2 ∧ PB C σ ∧
      (σ.reg .rcx = 0 ∨ ∃ v p, OkW C σ v p ∧ σ.reg .rcx = BitVec.ofNat 64 (C.b + p))
  | .p0b5, σ => σ.rip = 0x4060b5 ∧ PB C σ ∧ Res C σ
  | .p0b9, σ => σ.rip = 0x4060b9 ∧ σ.reg .rsp = 0x4479b0 ∧ Saved3 C σ ∧ PM C σ ∧ Res C σ
  | .p0ba, σ => σ.rip = 0x4060ba ∧ σ.reg .rsp = 0x4479b8 ∧ σ.reg .rbx = C.A.regValue .rbx ∧
      Saved3 C σ ∧ PM C σ ∧ Res C σ
  | .p0bc, σ => σ.rip = 0x4060bc ∧ σ.reg .rsp = 0x4479c0 ∧ σ.reg .rbx = C.A.regValue .rbx ∧
      σ.reg .r14 = C.A.regValue .r14 ∧ Saved3 C σ ∧ PM C σ ∧ Res C σ
  | .p0bd, σ => σ.rip = 0x4060bd ∧ σ.reg .rsp = 0x4479c8 ∧ σ.reg .rbx = C.A.regValue .rbx ∧
      σ.reg .r14 = C.A.regValue .r14 ∧ σ.reg .rbp = C.A.regValue .rbp ∧ Saved3 C σ ∧ PM C σ ∧
      Res C σ
  | .p0be, σ => σ.rip = 0x4060be ∧ PB C σ ∧ ∃ v p, V3 C σ v p ∧ p + v ≤ C.raw.size
  | .p0c1, σ => σ.rip = 0x4060c1 ∧ PB C σ ∧ ∃ v p, V3 C σ v p ∧ p + v ≤ C.raw.size ∧
      σ.reg .rsi = BitVec.ofNat 64 p
  | .p0c4, σ => σ.rip = 0x4060c4 ∧ PB C σ ∧ ∃ v p, V3 C σ v p ∧ p + v ≤ C.raw.size ∧
      σ.reg .rsi = BitVec.ofNat 64 (p + v) ∧ σ.flags.CF = false
  | .p0ca, σ => σ.rip = 0x4060ca ∧ PB C σ ∧ ∃ v p, V3 C σ v p ∧ p + v ≤ C.raw.size ∧
      σ.reg .rsi = BitVec.ofNat 64 (p + v)
  | .p0cd, σ => σ.rip = 0x4060cd ∧ PB C σ ∧ ∃ v p, V3 C σ v p ∧ p + v ≤ C.raw.size ∧
      σ.reg .rsi = BitVec.ofNat 64 (p + v) ∧ (σ.flags.CF || σ.flags.ZF) = true
  | .p0d3, σ => σ.rip = 0x4060d3 ∧ PB C σ ∧ ∃ v p, V3 C σ v p ∧ p + v ≤ C.raw.size ∧
      σ.reg .rsi = BitVec.ofNat 64 (p + v)
  | .p0d6, σ => σ.rip = 0x4060d6 ∧ PB C σ ∧ ∃ v p, V3 C σ v p ∧ p + v ≤ C.raw.size ∧
      σ.reg .rsi = BitVec.ofNat 64 (p + v) ∧ σ.reg .r8 = BitVec.ofNat 64 C.b
  | .p0da, σ => σ.rip = 0x4060da ∧ PB C σ ∧ ∃ v p, H3 C v p ∧ p + v ≤ C.raw.size ∧
      σ.reg .rax = BitVec.ofNat 64 v ∧ σ.reg .rsi = BitVec.ofNat 64 (p + v) ∧
      σ.reg .rcx = BitVec.ofNat 64 (C.b + p)
  | .loop, σ => inLoop σ.rip.toNat = true ∧ PB C σ ∧ LoopW C σ
  | .p28c, σ => σ.rip = 0x40628c ∧ PB C σ ∧ LoopW C σ
  | .p290, σ => σ.rip = 0x406290 ∧ PB C σ ∧ ∃ v p, OkW C σ v p ∧
      σ.reg .rcx = BitVec.ofNat 64 (C.b + p)
  | .p295, σ => σ.rip = 0x406295 ∧ PB C σ
  | .p299, σ => σ.rip = 0x406299 ∧ PB C σ

/-- One own step from a position. -/
def PostStep (C : TCtx) (q : Post) : Prop :=
  ∀ {h x w y i es h' v}, Invariant installed h x w →
    Invariant installed h' y v → Control.selected x →
    Engine.step P x (.run i) = .next y es → q.holds C (snap x) →
    Control.selected y ∧ ∃ q' : Post, q'.holds C (snap y)

/-! ### Frame helpers -/

theorem PM.low {C : TCtx} (F : TFacts C) {σ : Snap} (pm : PM C σ) {z : Nat} (hz : z < 0x4479d0) :
    σ.mem z = Control.gateByte C.r0 z :=
  pm z (by have := F.o_lo; omega) (by have := F.d_lo; omega)

theorem PM.step {C : TCtx} {x y : KernelState}
    (mem : ∀ z, ¬ (C.o ≤ z ∧ z < C.o + 0x10) → ¬ (C.d + 0x10 ≤ z ∧ z < C.d + 0x18) →
      Control.gateByte y z = Control.gateByte x z) (pm : PM C (snap x)) : PM C (snap y) :=
  fun z h1 h2 => (mem z h1 h2).trans (pm z h1 h2)

theorem PB.step {C : TCtx} {x y : KernelState}
    (r4 : y.regValue .rsp = x.regValue .rsp) (r3 : y.regValue .rbx = x.regValue .rbx)
    (r14 : y.regValue .r14 = x.regValue .r14) (r12 : y.regValue .r12 = x.regValue .r12)
    (r13 : y.regValue .r13 = x.regValue .r13) (r15 : y.regValue .r15 = x.regValue .r15)
    (mem : ∀ z, ¬ (C.o ≤ z ∧ z < C.o + 0x10) → ¬ (C.d + 0x10 ≤ z ∧ z < C.d + 0x18) →
      Control.gateByte y z = Control.gateByte x z) (pb : PB C (snap x)) : PB C (snap y) :=
  ⟨r4.trans pb.1, r3.trans pb.2.1, r14.trans pb.2.2.1,
    ⟨r12.trans pb.2.2.2.1.1, r13.trans pb.2.2.2.1.2.1, r15.trans pb.2.2.2.1.2.2⟩,
    PM.step mem pb.2.2.2.2⟩

theorem PB.gpr {C : TCtx} {x y : KernelState} (g : y.GPR = x.GPR) (e : y.external = x.external)
    (pb : PB C (snap x)) : PB C (snap y) :=
  PB.step (AttestEnc.reg_of_gpr g _) (AttestEnc.reg_of_gpr g _) (AttestEnc.reg_of_gpr g _)
    (AttestEnc.reg_of_gpr g _) (AttestEnc.reg_of_gpr g _) (AttestEnc.reg_of_gpr g _)
    (fun z _ _ => AttestEnc.gateByte_of_ext e z) pb

/-- A PC of tstr is a decoder PC. -/
theorem decPC_tstr {pc : Nat} (lo : 0x406060 ≤ pc) (hi : pc ≤ 0x40629e) : DecPC pc = true := by
  unfold DecPC
  apply List.any_eq_true.mpr
  refine ⟨⟨0x406060, 0x40629e, []⟩, by simp [decRow], ?_⟩
  rw [Sub.Kept.Span.has_iff]
  exact ⟨lo, hi⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
