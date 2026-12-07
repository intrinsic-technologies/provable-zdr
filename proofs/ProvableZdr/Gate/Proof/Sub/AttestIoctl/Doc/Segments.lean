import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Carry

/-! # The ATTEST arm's decode, between the decoder calls, statements

`gate_phase`'s ATTEST arm calls `map_max` (`0x402f52`), `tstr` (`0x402f84`), `map_max`
(`0x402fd3`), `tstr` (`0x403005`), `bstr_max` (`0x40304d`) and `memcpy` (`0x40309a`), all with
`rdi = 0x447b10` (the result), `rsi = 0x447a50` (`Dec`). Every failed check jumps to `0x4057dd`.
`SegK`: at the CALL after the `K`-th decoder call, that call's last RET step `e0` is earlier in
the history; since `e0` no PID-1 call completed; the `Dec`, result and reply bytes are those after
`e0`; the arguments of the next call are set; and the checks in between passed. All facts are about
`e0.after` (`u`) and the current state `s`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser
open Sub.SealSite (QuietEdge)

/-- `Dec` `[0x447a50, 0x447a69)`, the result `[0x447b10, 0x447b20)` and the reply buffer
`[0x44e040, 0x451040)`. -/
def DecodeBytes (a : Nat) : Prop :=
  (0x447a50 ≤ a ∧ a < 0x447a69) ∨ (0x447b10 ≤ a ∧ a < 0x447b20) ∨ (0x44e040 ≤ a ∧ a < 0x451040)

/-- The RET step `e0` (at a PC of `rets`, under the CALL `site` on `ch`) of the decoder call before
the current state, with `F e0.after`; every edge from `e0` on is quiet. -/
def SegFrom (site : Nat) (rets : List Nat) (h : List Edge) (F : KernelState → Prop) : Prop :=
  ∃ h0 e0 w0 rest i, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
    e0.decision = .run i ∧ Control.selected e0.before ∧ e0.before.RIP.toNat ∈ rets ∧
    (site :: ch) <+: Sub.Kept.callSites h0 ∧ (∀ y ∈ e0 :: rest, QuietEdge y) ∧ F e0.after

/-- The caller wrote nothing since `u`, and the next call's arguments are set. -/
def Kept (u s : KernelState) : Prop :=
  (∀ a, DecodeBytes a → Control.gateByte s a = Control.gateByte u a) ∧
    s.regValue .rbx = u.regValue .rbx ∧
    s.regValue .rdi = BitVec.ofNat 64 0x447b10 ∧ s.regValue .rsi = BitVec.ofNat 64 0x447a50

/-- The `map_max` checks (`cmp byte [rsp+0x140],1; je`, `cmp qword [rsp+0x148],1; jne`): the
result is not `Err` and its count is 1. -/
def MapChecks (u : KernelState) : Prop :=
  Control.gateByte u 0x447b10 ≠ some 1 ∧ wordAt u 0x447b18 1

/-- The `tstr` key checks for a key of 8 or 11 bytes: the slice pointer (`[rsp+0x140]`) is not 0,
its length (`[rsp+0x148]`) is the key's, and the key bytes are there. For "Attestation" the first 8
bytes are compared with `r14` (`xor r14,[rax]`), which must hold "Attestat". -/
def KeyChecks (u : KernelState) (key : ByteArray) (r14 : Prop) : Prop :=
  (∀ ptr, wordAt u 0x447b10 ptr → ptr ≠ 0) ∧ wordAt u 0x447b18 key.size ∧
    (r14 → ∀ ptr, wordAt u 0x447b10 ptr → 0x44e040 ≤ ptr → ptr + key.size ≤ 0x451040 →
      bytesAt u ptr key)

/-- Between `map_max` #1 (RET `0x4062f6`/`0x406304`) and `tstr` #1 (`0x402f84`). -/
def Seg1 : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x402f84 →
    ch <+: Sub.Kept.callSites h →
    SegFrom 0x402f52 [0x4062f6, 0x406304] h fun u =>
      Kept u s ∧ s.regValue .r14 = u.regValue .r14 ∧ MapChecks u

/-- Between `tstr` #1 (RET `0x4060bd`) and `map_max` #2 (`0x402fd3`): the key "Attestation",
with `r14` at `u` holding "Attestat" (`0x402db4`). -/
def Seg2 : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x402fd3 →
    ch <+: Sub.Kept.callSites h →
    SegFrom 0x402f84 [0x4060bd] h fun u =>
      Kept u s ∧ KeyChecks u "Attestation".toUTF8 (u.regValue .r14 = 0x7461747365747441)

/-- Between `map_max` #2 (RET `0x4062f6`/`0x406304`) and `tstr` #2 (`0x403005`). -/
def Seg3 : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x403005 →
    ch <+: Sub.Kept.callSites h →
    SegFrom 0x402fd3 [0x4062f6, 0x406304] h fun u => Kept u s ∧ MapChecks u

/-- Between `tstr` #2 (RET `0x4060bd`) and `bstr_max` (`0x40304d`): the key "document". -/
def Seg4 : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x40304d →
    ch <+: Sub.Kept.callSites h →
    SegFrom 0x403005 [0x4060bd] h fun u => Kept u s ∧ KeyChecks u "document".toUTF8 True

/-- Between `bstr_max` (RET `0x40635f`/`0x40639b`) and `memcpy` (`0x40309a`): the slice pointer is
not 0 and goes to `rsi`; `Dec` is at its end (`pos = len`); the length `n < 0x363a` goes to `r14`
and `rdx`; `rdi = rbx + 0x1030a9`. -/
def Seg5 : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x40309a →
    ch <+: Sub.Kept.callSites h →
    SegFrom 0x40304d [0x40635f, 0x40639b] h fun u =>
      (∀ a, DecodeBytes a → Control.gateByte s a = Control.gateByte u a) ∧
      s.regValue .rdi = u.regValue .rbx + 0x1030a9 ∧
      (∀ ptr, wordAt u 0x447b10 ptr → ptr ≠ 0 ∧ s.regValue .rsi = BitVec.ofNat 64 ptr) ∧
      (∀ pos len, wordAt u 0x447a60 pos → wordAt u 0x447a58 len → pos % 2^64 = len % 2^64) ∧
      (∀ n, wordAt u 0x447b18 n → n % 2^64 < 0x363a ∧ s.regValue .r14 = BitVec.ofNat 64 n ∧
        s.regValue .rdx = BitVec.ofNat 64 n)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
