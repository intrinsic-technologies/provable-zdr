import ProvableZdr.Gate.Census.Rows.F4062b0
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4062b0
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderHead
import ProvableZdr.Gate.Proof.Sub.Port.JumpExact
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Contracts

/-! # `Dec::map_max` (`0x4062b0`): one PID-1 step at each position

The activation entered from `gate_phase` (`0x402f52`, `0x402fd3`), whose `rsp` is `phaseSP =
0x4479d0`. After `push rbx; sub rsp,0x20` the frame is `rsp = 0x4479a0`; `head`'s output is the
local at `0x4479a8` (tag), `0x4479b0` (major), `0x4479b8` (value); the saved `rbx` is the word at
`0x4479c0`.

* Before the inner CALL (`Pre`): the bytes outside `[0x4479c0, 0x4479d0)` are the CALL state's.
* After `head` returns (`Post`), with `u` the state after `head`'s RET: the bytes are `u`'s, and
  outside `[o, o + 0x10)` once `map_max` has stored its result.

Each lemma is one accepted PID-1 instruction at one position. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess X86.Helpers CallSetup
open ProvableZdr.Gate.Proof.AttestEnc CryptoBridge

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-- The CALL state of the activation and its arguments. -/
structure Act where
  s : KernelState
  o : Nat
  d : Nat
  b : Nat
  raw : ByteArray
  pos : Nat

/-- `rbp`, `r12`–`r15` are the CALL state's. -/
def Saved5 (A : Act) (t : KernelState) : Prop :=
  t.regValue .rbp = A.s.regValue .rbp ∧ t.regValue .r12 = A.s.regValue .r12 ∧
    t.regValue .r13 = A.s.regValue .r13 ∧ t.regValue .r14 = A.s.regValue .r14 ∧
    t.regValue .r15 = A.s.regValue .r15

theorem Saved5.of_regs {A : Act} {t u : KernelState} (k : Saved5 A t)
    (same : ∀ r : X86.Syntax.Reg, r ≠ .rsp → r ≠ .rax → r ≠ .rbx → r ≠ .rdi →
      u.regValue r = t.regValue r) : Saved5 A u :=
  ⟨(same _ (by decide) (by decide) (by decide) (by decide)).trans k.1,
    (same _ (by decide) (by decide) (by decide) (by decide)).trans k.2.1,
    (same _ (by decide) (by decide) (by decide) (by decide)).trans k.2.2.1,
    (same _ (by decide) (by decide) (by decide) (by decide)).trans k.2.2.2.1,
    (same _ (by decide) (by decide) (by decide) (by decide)).trans k.2.2.2.2⟩

/-- Bytes outside `map_max`'s push slots are the CALL state's. -/
def PreMem (A : Act) (t : KernelState) : Prop :=
  ∀ x, (x < 0x4479c0 ∨ 0x4479d0 ≤ x) → Control.gateByte t x = Control.gateByte A.s x

/-- Positions before the inner CALL. -/
inductive Pre where
  | b0 | b1 | b5 | b8 | bd
  deriving DecidableEq

def Pre.holds (A : Act) : Pre → KernelState → Prop
  | .b0, t => t.RIP = 0x4062b0 ∧ t.regValue .rsp = 0x4479c8 ∧ t.regValue .rdi = BitVec.ofNat 64 A.o ∧
      t.regValue .rbx = A.s.regValue .rbx
  | .b1, t => t.RIP = 0x4062b1 ∧ t.regValue .rsp = 0x4479c0 ∧ t.regValue .rdi = BitVec.ofNat 64 A.o ∧
      AttestWord t 0x4479c0 (A.s.regValue .rbx)
  | .b5, t => t.RIP = 0x4062b5 ∧ t.regValue .rsp = 0x4479a0 ∧ t.regValue .rdi = BitVec.ofNat 64 A.o ∧
      AttestWord t 0x4479c0 (A.s.regValue .rbx)
  | .b8, t => t.RIP = 0x4062b8 ∧ t.regValue .rsp = 0x4479a0 ∧ t.regValue .rbx = BitVec.ofNat 64 A.o ∧
      AttestWord t 0x4479c0 (A.s.regValue .rbx)
  | .bd, t => t.RIP = 0x4062bd ∧ t.regValue .rsp = 0x4479a0 ∧ t.regValue .rbx = BitVec.ofNat 64 A.o ∧
      t.regValue .rdi = 0x4479a8 ∧ AttestWord t 0x4479c0 (A.s.regValue .rbx)

/-- The facts at every position before the inner CALL. -/
def PreAt (A : Act) (t : KernelState) : Prop :=
  (∃ p : Pre, p.holds A t) ∧ t.regValue .rsi = BitVec.ofNat 64 A.d ∧ Saved5 A t ∧ PreMem A t

theorem word_of_same {s u : KernelState} {a : Nat} {v : BitVec 64} (w : AttestWord s a v)
    (same : ∀ x, a ≤ x → x < a + 8 → Control.gateByte u x = Control.gateByte s x) : AttestWord u a v :=
  fun j hj => (same _ (by omega) (by omega)).trans (w j hj)

/-- One step from a position before the inner CALL, other than the CALL itself. -/
theorem pre_step {A : Act} {h t w i u es g} (inv : Invariant installed h t w) (on : Control.selected t)
    (mu : Control.MachineControl g u)
    (p : Pre) (src : p.holds A t) (rsi : t.regValue .rsi = BitVec.ofNat 64 A.d) (kept : Saved5 A t)
    (mem : PreMem A t) (notCall : p ≠ .bd) (step : Engine.step P t (.run i) = .next u es) :
    KernelTables t u ∧ stackChange ⟨t, .run i, u, es⟩ = .keep ∧ PreAt A u := by
  have m := inv.endpoint.refined.machine
  cases p with
  | bd => exact (notCall rfl).elim
  | b0 =>
    obtain ⟨pc, sp, di, bx⟩ := src
    obtain ⟨tbl, eff, frame, _⟩ := row_step_mem Census.F4062b0.row4062b0 m on pc step
    have regs := Sub.Kept.RegRows.R4062b0.reg4062b0 inv on (by rw [pc]; rfl) step
    have slot : (pushAddr t) = 0x4479c0 := by
      unfold pushAddr stackPtr; change t.regValue .rsp - 8 = _; rw [sp]; rfl
    have spU : u.regValue .rsp = 0x4479c0 := by
      have w : u.regValue .rsp = pushAddr t := eff.writes.1
      rw [w, slot]
    have word : memLoad u.external (pushAddr t) 64 = t.regValue .rbx := eff.writes.2
    rw [slot] at word
    have onU := selected_of_tables tbl on
    refine ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel), ⟨⟨.b1, eff.rip, spU, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
    · exact (regs .rdi (by decide)).trans di
    · rw [← bx]; exact AttestWord.of_memLoad mu onU word (by decide) (by decide)
    · exact (regs .rsi (by decide)).trans rsi
    · exact kept.of_regs fun r h1 _ _ _ => regs r (by simpa using h1)
    · intro x hx
      refine (frame x ?_).trans (mem x hx)
      intro wb hw
      change wb ∈ writeBytes ⟨(Operand.reg 4 : Operand 64), pushAddr t⟩ ++
        (writeBytes ⟨(Operand.mem (pushAddr t) : Operand 64), t.regValue .rbx⟩ ++ []) at hw
      simp only [List.append_nil] at hw
      rcases List.mem_append.mp hw with bad | good
      · cases bad
      · have := writeBytes_mem64_in (n := 0x4479c0) (by rw [slot]; rfl) (by decide) wb good
        omega
  | b1 =>
    obtain ⟨pc, sp, di, saved⟩ := src
    obtain ⟨tbl, eff, same⟩ := row_step_quiet Census.F4062b0.row4062b1 m on pc step rfl
    have regs := Sub.Kept.RegRows.R4062b0.reg4062b1 inv on (by rw [pc]; rfl) step
    have spU : u.regValue .rsp = 0x4479a0 := by
      have w : u.regValue .rsp = t.regValue .rsp - (0x20 : BitVec 8).signExtend 64 := eff.writes
      rw [w, sp]; rfl
    refine ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
      ⟨⟨.b5, eff.rip, spU, (regs .rdi (by decide)).trans di, word_of_same saved fun x _ _ => same x⟩,
        (regs .rsi (by decide)).trans rsi, kept.of_regs fun r h1 _ _ _ => regs r (by simpa using h1),
        fun x hx => (same x).trans (mem x hx)⟩⟩
  | b5 =>
    obtain ⟨pc, sp, di, saved⟩ := src
    obtain ⟨tbl, eff, same⟩ := row_step_quiet Census.F4062b0.row4062b5 m on pc step rfl
    have regs := Sub.Kept.RegRows.R4062b0.reg4062b5 inv on (by rw [pc]; rfl) step
    have bxU : u.regValue .rbx = t.regValue .rdi := eff.writes
    refine ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
      ⟨⟨.b8, eff.rip, (regs .rsp (by decide)).trans sp, bxU.trans di,
          word_of_same saved fun x _ _ => same x⟩,
        (regs .rsi (by decide)).trans rsi, kept.of_regs fun r _ _ h3 _ => regs r (by simpa using h3),
        fun x hx => (same x).trans (mem x hx)⟩⟩
  | b8 =>
    obtain ⟨pc, sp, bx, saved⟩ := src
    obtain ⟨tbl, eff, same⟩ := row_step_quiet Census.F4062b0.row4062b8 m on pc step rfl
    have regs := Sub.Kept.RegRows.R4062b0.reg4062b8 inv on (by rw [pc]; rfl) step
    have diU : u.regValue .rdi = t.regValue .rsp + 8 := eff.writes
    refine ⟨tbl, stackChange_of_keepPC (by rw [pc]; decide +kernel),
      ⟨⟨.bd, eff.rip, (regs .rsp (by decide)).trans sp, (regs .rbx (by decide)).trans bx,
          by rw [diU, sp]; rfl, word_of_same saved fun x _ _ => same x⟩,
        (regs .rsi (by decide)).trans rsi, kept.of_regs fun r _ _ _ h4 => regs r (by simpa using h4),
        fun x hx => (same x).trans (mem x hx)⟩⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
