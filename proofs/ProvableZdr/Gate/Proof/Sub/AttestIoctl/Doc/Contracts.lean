import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Statement
import ProvableZdr.Gate.Proof.Crypto.Observed
import ProvableZdr.Gate.Proof.Sub.Kept.Row

/-! # `DocRecordAt`: the split

Statements only. The nsm_cbor decoder functions get one function contract each, in the style of
`memcpy_leg`: at a RET of the function, entered from one of its CALL sites, the CALL state of the
same history and a relation between the two states. Every contract is lenient (`strict = 0`) and
reads the reply through `Dec` at `d` (`buf` at `d`, `len` at `d+8`, `pos` at `d+0x10`, `strict`
at `d+0x18`). The value of a head is the Spec's own `cborHead`, so no separate CBOR spec is needed.

* `TakeLeg` (`Dec::take` `0x406010`, inside `head`), `HeadLeg` (`Dec::head` `0x405e70`),
  `MapMaxLeg` (`0x4062b0`), `TstrLeg` (`0x406060`), `BstrMaxLeg` (`0x406310`).
* Caller side: `ReplyAt` (the reply bytes at the first decoder CALL), `DecodeAt` (the document at
  the memcpy CALL `0x40309a`), `ArmExitsNever` (the other arms' non-negative exits into the shared
  epilogue never run under the ATTEST chain), `DocExit` (at `0x400d4d` a non-negative `rax` is the
  document exit), `DocMonitor` (the session phase at `0x400d4d`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-- `Dec { buf := b, len := raw.size, pos, strict := false }` at `d`, with `raw` at `b`. -/
def DecAt (s : KernelState) (d b : Nat) (raw : ByteArray) (pos : Nat) : Prop :=
  wordAt s d b ∧ wordAt s (d + 8) raw.size ∧ wordAt s (d + 0x10) pos ∧
    Control.gateByte s (d + 0x18) = some 0 ∧ bytesAt s b raw

/-- The callee-saved registers and `rsp` of the CALL state are back after the RET. -/
def CalleeSaved (s u : KernelState) : Prop :=
  ∀ r ∈ [X86.Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15, .rsp], u.regValue r = s.regValue r

/-- A call into gate code: at a RET in `rets`, with a CALL site in `sites` on top of the call
sites, the CALL state of the same history, its callee-saved registers, `R call ret-after`, and PID 1
selected at the source of the CALL edge and of every edge of the body (so no PID-1 call completes
there: `no_call_of_shown`). -/
def Leg (sites rets : List Nat) (R : KernelState → KernelState → Prop) : Prop :=
  ∀ {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i} {site : Nat},
    Invariant installed h0 e0.before w0 → Control.selected e0.before →
    e0.before.RIP.toNat ∈ rets → e0.decision = .run i →
    Engine.step P e0.before (.run i) = .next e0.after e0.events →
    site ∈ sites → [site] <+: Sub.Kept.callSites h0 →
    ∃ pre call body c, h0 = pre ++ call :: body ∧
      Sub.Kept.callSites h0 = site :: Sub.Kept.callSites pre ∧
      Invariant installed pre call.before c ∧ Control.selected call.before ∧
      call.before.RIP.toNat = site ∧ CalleeSaved call.before e0.after ∧ R call.before e0.after ∧
      ∀ y ∈ call :: body, Control.selected y.before

/-- The arguments every contract assumes at the CALL: `rdi = o`, `rsi = d`, `Dec` at `d`. -/
def Args (s : KernelState) (o d b : Nat) (raw : ByteArray) (pos : Nat) : Prop :=
  s.regValue .rdi = BitVec.ofNat 64 o ∧ s.regValue .rsi = BitVec.ofNat 64 d ∧ DecAt s d b raw pos

/-! ### The five decoder contracts -/

/-! ### The caller side -/

/-- The CALL sites below `gate_phase` on the ATTEST arm: `record_phase`'s, then `gate_main`'s. -/
def ch : List Nat := [0x400020, 0x400d48]

/-- The other arms' exits into the shared epilogue `0x4057e4` (`0x402bd8`–`0x402bda`,
`0x4030e0`–`0x40310c`) never run under the ATTEST chain. Proof: `rdx = 1` from `0x400d40` to the
dispatch `0x4011c0` gives index 0, and a marker row anchored at the other dispatch targets
reaches those exits. -/
def ArmExitsNever : Prop :=
  Sub.Kept.Never ⟨0x402bd8, 0x402bda, ch⟩ ∧ Sub.Kept.Never ⟨0x4030e0, 0x40310c, ch⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
