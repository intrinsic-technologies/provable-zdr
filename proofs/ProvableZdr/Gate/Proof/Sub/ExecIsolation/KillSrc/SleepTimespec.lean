import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteCore
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteAtDefs
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.EngineZ
import ProvableZdr.Gate.Census.Prov.ClockArithmetic
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4011a0P09
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P09
import ProvableZdr.Gate.Proof.Pid1Prov.ClockSampleWords
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Machine.Extra.WaitOperands
import ProvableZdr.Gate.Contracts.Launch.DeadlinesSite
import ProvableZdr.Gate.Proof.ReceiveBuffer

/-! # Slice C: `SleepTimespec` at states with source facts

This is the part of `SleepTimespec` that does not import the history induction (moved from
`Sub/ExecIsolation/SleepTimespec.lean`, which keeps the Invariant-only forms `sleepBytes_holds`,
`sleepTimespec_of` and `sleepOrigin` on top of it). The bytes row's sleep-wrapper call
obligation reads the call's arguments off its issue (`issue_args_src`), which needs the source
facts of the issue, so the row runs on `KillSrc.Row.holds_srcZ` (`KillSrc/EngineZ.lean`), whose
call obligations receive them. Forms with source facts: `sleep_args`, `sleepBytes_holds_src`,
`sleepTimespec_at`, `sleepOrigin_src`.

At PID 1's saved launch sleep the timespec at `[rsp+0x160]` = 0x447b30 is the kill deadline.

* The walk. From the clock continuation 0x4036e0 to the test 0x40379c (36 rows of the main proof's
  `clockPath`): 0x403725 to 0x403735 compute `rcx = T + r15 * 10^6` with
  `T = sec * 10^9 + ns` from the clock words 0x447bb0/0x447bb8, both `jo` falling through;
  0x40373b to 0x403780 split it by the magic division (`M = ceil(2^90 / 10^9)`, the high word of
  the signed product shifted right by 26, plus its sign bit, which is 0) into the quotient `rsi`
  and the remainder `rcx`; 0x40378c and 0x403794 store them at 0x447b30 and 0x447b38. The stores
  are the only writes of the walk, so the clock words at 0x447bb0 are kept.
* The bytes row `sleepBytes`. Nothing PID 1 executes or calls from the test 0x40379c to the sleep
  writes 0x447b30..0x447b40 or 0x447bb0..0x447bc0. The calls are the fork (57), the three closes
  (3) and the sleep, which is absolute (TIMER_ABSTIME), so it saves no remainder.
* At the sleep, the clock words decode to the active attempt's sample `t` (premise
  `SampleInBuffer`). With `r15 = 499700` (premise `KillOffsetAtClock`) the stamp decodes to
  `t + 499700 * 10^6`, which is `requestDeadlines t 500000`'s kill deadline.

Premises:
* `KillOffsetAtClock`: `r15 = 499700` at 0x4036e0, from the CONFIG word 0x44e030 loaded at
  0x4036b3, proved in `KillOffset.lean` modulo the main proof's `OutputSpill`;
* `SampleInBuffer`: at the sleep the clock buffer 0x447bb0 holds the active attempt's sample,
  proved in `SampleInBuffer.lean` (from `sleepOrigin` below). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov
open Census.F4011a0P09 X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Sub.Kept Sub.Pid1OpenSites.Launch

namespace SleepTimespecProof

/-! ## Premises -/

/-- Premise (proved from the CONFIG word): at the clock
continuation 0x4036e0, `r15` holds the configured kill offset 499700. 0x4036b3 loads it from
CONFIG+0x28 = 0x44e030, which boot stores at 0x400b0a, and 0x4036b7 to 0x4036db keep it. -/
def KillOffsetAtClock : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
    Control.selected s → s.RIP = 0x4036e0 → s.regValue .r15 = 499700

/-- `KillOffsetAtClock` at a state with source facts. -/
def KillOffsetAtClockAt : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → SourceFacts h s →
    Control.selected s → s.RIP = 0x4036e0 → s.regValue .r15 = 499700

/-- At PID 1's saved launch sleep the clock buffer 0x447bb0 still holds the active attempt's sample
(proved: `sampleInBuffer`, `Sub/ExecIsolation/SampleInBuffer.lean`). The monitor sets `q.t` from that
buffer at the clock reply (`sampledAttempt_at_pendingFork`) and keeps it. Nothing from the clock
reply to the sleep writes the buffer: the clock return path, the fork, the closes, and the sleep,
which is absolute. -/
def SampleInBuffer : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {task : Task} {entry : SyscallEntry}
    {i : Nat} {q : Attempt} {t : Nat},
    Invariant installed h s w → SavedCall h s task entry 230 → [0x403849] <+: callSites h →
    Active h i q → q.t = some t → timespec s 0x447bb0 = some t

/-- `SampleInBuffer` at a state with source facts. -/
def SampleInBufferAt : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {task : Task} {entry : SyscallEntry}
    {i : Nat} {q : Attempt} {t : Nat},
    Invariant installed h s w → SourceFacts h s → SavedCall h s task entry 230 →
    [0x403849] <+: callSites h → Active h i q → q.t = some t → timespec s 0x447bb0 = some t

/-! ## Registers along the walk -/

/-- The registers each of the first 36 clock rows may assign (`Sub/Kept/RegRows/R4011a0P09`). -/
private def clockRegs : List (Nat × List X86.Syntax.Reg) := [
  (0x4036e0, []),
  (0x4036e3, []),
  (0x4036e9, [.rax]),
  (0x4036f1, []),
  (0x4036f4, []),
  (0x4036fa, [.rcx]),
  (0x403702, []),
  (0x403709, []),
  (0x40370f, [.r12]),
  (0x403716, []),
  (0x40371c, [.r12]),
  (0x40371f, []),
  (0x403725, [.rcx]),
  (0x40372c, []),
  (0x403732, [.rcx]),
  (0x403735, []),
  (0x40373b, [.rdi]),
  (0x403745, [.rax]),
  (0x403748, [.rax, .rdx]),
  (0x40374b, [.rax]),
  (0x403752, []),
  (0x403758, [.r12]),
  (0x40375b, []),
  (0x403761, [.rsi]),
  (0x403764, [.r15]),
  (0x40376b, [.rax]),
  (0x40376e, [.rax]),
  (0x403772, [.rsi]),
  (0x403776, [.rsi]),
  (0x403779, [.rax]),
  (0x403780, [.rcx]),
  (0x403783, [.rax]),
  (0x403786, [.rax, .rdx]),
  (0x403789, [.rbp]),
  (0x40378c, []),
  (0x403794, [])]

open Sub.Kept.RegRows.R4011a0P09 in
private theorem clockRegs_spec : ∀ p ∈ clockRegs, RegSpec p.1 p.2 := by
  intro p mem
  simp only [clockRegs, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reg4036e0
  · exact reg4036e3
  · exact reg4036e9
  · exact reg4036f1
  · exact reg4036f4
  · exact reg4036fa
  · exact reg403702
  · exact reg403709
  · exact reg40370f
  · exact reg403716
  · exact reg40371c
  · exact reg40371f
  · exact reg403725
  · exact reg40372c
  · exact reg403732
  · exact reg403735
  · exact reg40373b
  · exact reg403745
  · exact reg403748
  · exact reg40374b
  · exact reg403752
  · exact reg403758
  · exact reg40375b
  · exact reg403761
  · exact reg403764
  · exact reg40376b
  · exact reg40376e
  · exact reg403772
  · exact reg403776
  · exact reg403779
  · exact reg403780
  · exact reg403783
  · exact reg403786
  · exact reg403789
  · exact reg40378c
  · exact reg403794

/-- The row at `pc` is listed and does not assign `reg`. -/
private def freeAt (reg : X86.Syntax.Reg) (pc : Nat) : Bool :=
  clockRegs.any fun p => p.1 == pc && decide (reg ∉ p.2)

private theorem rowKeeps {j s t} (row : ClockRow j s t) {assigned : List X86.Syntax.Reg}
    (spec : RegSpec (clockPath.pc j).toNat assigned) {reg : X86.Syntax.Reg} (out : reg ∉ assigned) :
    t.regValue reg = s.regValue reg := by
  obtain ⟨_, _, i, u, es, inv, on, pc, run, _, view⟩ := row
  exact (Receive.register_view view reg).trans (spec inv on (congrArg BitVec.toNat pc) run reg out)

/-- A register no row from `k` on assigns has its value at row `k` (on some prefix of the walk). -/
private theorem keptAlong {origin n t} (tr : ClockRows origin n t) (k : Nat) (le : k ≤ n)
    (reg : X86.Syntax.Reg) (free : ∀ j, k ≤ j → j < n → freeAt reg (clockPath.pc j).toNat = true) :
    ∃ s, ClockRows origin k s ∧ t.regValue reg = s.regValue reg := by
  induction tr with
  | nil =>
    obtain rfl : k = 0 := by omega
    exact ⟨_, .nil, rfl⟩
  | @snoc j a b prv row ih =>
    by_cases latest : k = j + 1
    · subst latest
      exact ⟨_, .snoc prv row, rfl⟩
    · obtain ⟨s, pre, eq⟩ := ih (by omega) (fun j lo hi => free j lo (by omega))
      obtain ⟨p, mem, ok⟩ := List.any_eq_true.mp (free j (by omega) (by omega))
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      have spec : RegSpec p.1 p.2 := clockRegs_spec p mem
      rw [ok.1] at spec
      exact ⟨s, pre, (rowKeeps row spec ok.2).trans eq⟩

private theorem freeOf {n k : Nat} {reg : X86.Syntax.Reg}
    (table : ∀ i : Fin n, k ≤ i.val → freeAt reg (clockPath.pc i.val).toNat = true) :
    ∀ j, k ≤ j → j < n → freeAt reg (clockPath.pc j).toNat = true :=
  fun j lo hi => table ⟨j, hi⟩ lo

/-! ## The arithmetic of the walk -/

private theorem positive (x : BitVec 64) (lt : x.toNat < 2^63) : x.toInt = (x.toNat : Int) :=
  BitVec.toInt_eq_toNat_of_msb (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega))

private theorem ofNat_of_toInt {x : BitVec 64} {k : Nat} (eq : x.toInt = (k : Int)) :
    x = BitVec.ofNat 64 k ∧ k < 2^63 := by
  have cond := BitVec.toInt_eq_toNat_cond x
  have lt := x.isLt
  split at cond
  · refine ⟨BitVec.eq_of_toNat_eq ?_, by omega⟩
    rw [BitVec.toNat_ofNat]
    omega
  · omega

/-- Adapted from rows 8 to 11 of `clockReplyDeadline_of_rows` (`Census/Prov/ClockArithmetic.lean`):
the sampled time in R12. -/
private theorem time_of_rows {origin t} (trace : ClockRows origin 12 t) :
    (t.regValue .r12).toInt = (memLoad origin.external 0x447bb0 64).toInt * 1000000000 +
      (memLoad origin.external 0x447bb8 64).toInt := by
  obtain ⟨s11,p11,r11⟩ := trace.last
  obtain ⟨s10,p10,r10⟩ := p11.last
  obtain ⟨s9,p9,r9⟩ := p10.last
  obtain ⟨s8,p8,r8⟩ := p9.last
  obtain ⟨_,_,_,sec,ns⟩ := clockInputs_of_rows p8
  obtain ⟨_,_,_,u8,_,_,_,m8,v8,_⟩ := ClockRow.effects r8 row40370f rfl (fun _ _ => rfl)
  obtain ⟨f9,_,g9⟩ := ClockRow.guardFallThrough r9 0 0x271 (by decide) (by decide) (by decide +kernel) (by decide)
  have flag8 : (StatusFlags.ofRFLAGS u8.RFLAGS).OF =
      ((BitVec.ofInt 64 ((s8.regValue .rax).toInt * 1000000000)).toInt != (s8.regValue .rax).toInt * 1000000000) :=
    m8.flags.2.2.2.2.2
  change (StatusFlags.ofRFLAGS s9.RFLAGS).OF = false at f9
  rw [v8.cpu] at f9
  have word8 : u8.regValue .r12 = BitVec.ofInt 64 ((s8.regValue .rax).toInt * 1000000000) := m8.writes
  have cc8 : u8.regValue .rcx = s8.regValue .rcx := m8.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl
  have scaled : (s10.regValue .r12).toInt = (s8.regValue .rax).toInt * 1000000000 := by
    have eq : s10.regValue .r12 = u8.regValue .r12 :=
      (congrArg (fun g => g[12]) g9).trans (Receive.register_view v8 .r12)
    rw [eq,word8]; exact bne_eq_false_iff_eq.mp (flag8.symm.trans f9)
  have nano : s10.regValue .rcx = s8.regValue .rcx :=
    (congrArg (fun g => g[1]) g9).trans ((Receive.register_view v8 _).trans cc8)
  obtain ⟨_,_,_,u10,_,_,_,a10,v10,_⟩ := ClockRow.effects r10 row40371c rfl (fun _ _ => rfl)
  obtain ⟨f11,_,g11⟩ := ClockRow.guardFallThrough r11 0 0x268 (by decide) (by decide) (by decide +kernel) (by decide)
  change (StatusFlags.ofRFLAGS s11.RFLAGS).OF = false at f11
  rw [v10.cpu] at f11
  have flag10 : (StatusFlags.ofRFLAGS u10.RFLAGS).OF = (addSpec (s10.regValue .r12) (s10.regValue .rcx)).2.OF :=
    a10.flags.2.2.2.2.2
  have word10 : u10.regValue .r12 = s10.regValue .r12 + s10.regValue .rcx := a10.writes
  have eq : t.regValue .r12 = u10.regValue .r12 :=
    (congrArg (fun g => g[12]) g11).trans (Receive.register_view v10 .r12)
  rw [eq,word10,BitVec.toInt_add_of_not_saddOverflow ((add_clock_flag _ _).mp (flag10.symm.trans f11)),
    scaled,nano,sec,ns]

/-- Rows 12 to 15: `imul rcx, r15, 10^6`, `jo`, `add rcx, r12`, `jo`. -/
private theorem kill_of_rows {origin t} (trace : ClockRows origin 16 t) :
    (t.regValue .rcx).toInt = (origin.regValue .r15).toInt * 1000000 +
      ((memLoad origin.external 0x447bb0 64).toInt * 1000000000 +
        (memLoad origin.external 0x447bb8 64).toInt) := by
  obtain ⟨s15,p15,r15⟩ := trace.last
  obtain ⟨s14,p14,r14⟩ := p15.last
  obtain ⟨s13,p13,r13⟩ := p14.last
  obtain ⟨s12,p12,r12⟩ := p13.last
  have time := time_of_rows p12
  obtain ⟨z,p0,keep15⟩ := keptAlong p12 0 (by decide) .r15 (freeOf (by decide +kernel))
  cases p0
  obtain ⟨_,_,_,u12,_,_,_,m12,v12,_⟩ := ClockRow.effects r12 row403725 rfl (fun _ _ => rfl)
  obtain ⟨f13,_,g13⟩ := ClockRow.guardFallThrough r13 0 0x25b (by decide) (by decide) (by decide +kernel) (by decide)
  have flag12 : (StatusFlags.ofRFLAGS u12.RFLAGS).OF =
      ((BitVec.ofInt 64 ((s12.regValue .r15).toInt * 1000000)).toInt != (s12.regValue .r15).toInt * 1000000) :=
    m12.flags.2.2.2.2.2
  change (StatusFlags.ofRFLAGS s13.RFLAGS).OF = false at f13
  rw [v12.cpu] at f13
  have word12 : u12.regValue .rcx = BitVec.ofInt 64 ((s12.regValue .r15).toInt * 1000000) := m12.writes
  have r12keep : u12.regValue .r12 = s12.regValue .r12 := m12.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  have scaled : (s14.regValue .rcx).toInt = (s12.regValue .r15).toInt * 1000000 := by
    have eq : s14.regValue .rcx = u12.regValue .rcx :=
      (congrArg (fun g => g[1]) g13).trans (Receive.register_view v12 .rcx)
    rw [eq, word12]; exact bne_eq_false_iff_eq.mp (flag12.symm.trans f13)
  have same12 : s14.regValue .r12 = s12.regValue .r12 :=
    (congrArg (fun g => g[12]) g13).trans ((Receive.register_view v12 _).trans r12keep)
  obtain ⟨_,_,_,u14,_,_,_,a14,v14,_⟩ := ClockRow.effects r14 row403732 rfl (fun _ _ => rfl)
  obtain ⟨f15,_,g15⟩ := ClockRow.guardFallThrough r15 0 0x252 (by decide) (by decide) (by decide +kernel) (by decide)
  change (StatusFlags.ofRFLAGS s15.RFLAGS).OF = false at f15
  rw [v14.cpu] at f15
  have flag14 : (StatusFlags.ofRFLAGS u14.RFLAGS).OF = (addSpec (s14.regValue .rcx) (s14.regValue .r12)).2.OF :=
    a14.flags.2.2.2.2.2
  have word14 : u14.regValue .rcx = s14.regValue .rcx + s14.regValue .r12 := a14.writes
  have eq : t.regValue .rcx = u14.regValue .rcx :=
    (congrArg (fun g => g[1]) g15).trans (Receive.register_view v14 .rcx)
  rw [eq, word14, BitVec.toInt_add_of_not_saddOverflow ((add_clock_flag _ _).mp (flag14.symm.trans f15)),
    scaled, same12, time, keep15]

/-- The kill deadline in nanoseconds, from the clock words at the walk's origin. -/
def killNs (origin : KernelState) : Nat :=
  (memLoad origin.external 0x447bb0 64).toNat * 1000000000 +
    (memLoad origin.external 0x447bb8 64).toNat + 499700000000

private theorem kill_value {origin t} (trace : ClockRows origin 16 t)
    (offset : origin.regValue .r15 = 499700) :
    t.regValue .rcx = BitVec.ofNat 64 (killNs origin) ∧ killNs origin < 2^63 := by
  obtain ⟨s8, p8⟩ := trace.prefix 8 (by decide)
  obtain ⟨_, secs, nanos, _, _⟩ := clockInputs_of_rows p8
  have v := kill_of_rows trace
  rw [offset, positive _ secs, positive (memLoad origin.external 0x447bb8 64) (by omega),
    show (499700 : BitVec 64).toInt = 499700 by decide] at v
  apply ofNat_of_toInt
  rw [v]
  unfold killNs
  omega

private theorem magic_nat (n : Nat) (lt : n < 2^63) :
    n * 1237940039285380275 / (2^64 * 2^26) = n / 1000000000 := by
  have r := Nat.mod_lt n (show 1000000000 > 0 by decide)
  have q : n / 1000000000 ≤ 9223372036 := by omega
  have prod : n * 1237940039285380275 = (2^64 * 2^26) * (n / 1000000000) +
      ((n / 1000000000) * 100875776 + (n % 1000000000) * 1237940039285380275) := by omega
  rw [prod, Nat.mul_add_div (by decide), Nat.div_eq_of_lt
    (a := (n / 1000000000) * 100875776 + (n % 1000000000) * 1237940039285380275) (by omega), Nat.add_zero]

/-- The magic division of 0x40373b to 0x403776: the high word of `n * M` (signed), shifted right
arithmetically by 26, plus its sign bit, is `n / 10^9`. -/
private theorem magic (n : Nat) (lt : n < 2^63) :
    (imulWideResult (BitVec.ofNat 64 n) (0x112e0be826d694b3 : BitVec 64)).2.sshiftRight 26 +
      (imulWideResult (BitVec.ofNat 64 n) (0x112e0be826d694b3 : BitVec 64)).2 >>> 63 =
      BitVec.ofNat 64 (n / 1000000000) := by
  have hn : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [positive _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm : (0x112e0be826d694b3 : BitVec 64).toInt = 1237940039285380275 := by decide
  have hp : (imulWideResult (BitVec.ofNat 64 n) (0x112e0be826d694b3 : BitVec 64)).2 =
      BitVec.ofNat 64 (n * 1237940039285380275 / 2^64) := by
    change BitVec.ofInt 64 ((BitVec.ofNat 64 n).toInt * (0x112e0be826d694b3 : BitVec 64).toInt / 2 ^ 64) = _
    rw [hn, hm, show (n : Int) * 1237940039285380275 / 2 ^ 64 =
      ((n * 1237940039285380275 / 2^64 : Nat) : Int) by omega]
    exact BitVec.ofInt_natCast 64 _
  have small : n * 1237940039285380275 / 2^64 < 2^63 := by omega
  have key : n * 1237940039285380275 / 2^64 / 2^26 = n / 1000000000 := by
    rw [Nat.div_div_eq_div_mul, magic_nat n lt]
  rw [hp]
  generalize n * 1237940039285380275 / 2^64 = p at small key ⊢
  have msb : (BitVec.ofNat 64 p).msb = false :=
    BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [BitVec.toNat_ofNat]; omega)
  rw [BitVec.sshiftRight_eq_of_msb_false msb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show p < 2^64 by omega), Nat.div_eq_of_lt small, Nat.add_zero, key]

/-- Rows 16 to 28: the quotient in RSI. RCX still holds the deadline. -/
private theorem quot_of_rows {origin t} (trace : ClockRows origin 29 t)
    (offset : origin.regValue .r15 = 499700) :
    t.regValue .rsi = BitVec.ofNat 64 (killNs origin / 1000000000) ∧
      t.regValue .rcx = BitVec.ofNat 64 (killNs origin) ∧ killNs origin < 2^63 := by
  obtain ⟨c16, pc16, keepC⟩ := keptAlong trace 16 (by decide) .rcx (freeOf (by decide +kernel))
  obtain ⟨cval, bound⟩ := kill_value pc16 offset
  refine ⟨?_, keepC.trans cval, bound⟩
  obtain ⟨s28,p28,r28⟩ := trace.last
  obtain ⟨s27,p27,r27⟩ := p28.last
  obtain ⟨s26,p26,r26⟩ := p27.last
  obtain ⟨s25,p25,r25⟩ := p26.last
  obtain ⟨s24,p24,r24⟩ := p25.last
  obtain ⟨s23,p23,r23⟩ := p24.last
  obtain ⟨s19,p19,keepD⟩ := keptAlong p23 19 (by decide) .rdx (freeOf (by decide +kernel))
  obtain ⟨s18,p18,r18⟩ := p19.last
  obtain ⟨s17,p17,r17⟩ := p18.last
  obtain ⟨s16,p16,r16⟩ := p17.last
  have cv16 := (kill_value p16 offset).1
  obtain ⟨_,_,_,u16,_,_,_,m16,v16,_⟩ := ClockRow.effects r16 row40373b rfl (fun _ _ => rfl)
  have rdi16 : u16.regValue .rdi = 0x112e0be826d694b3 := m16.writes
  have rcx16 : u16.regValue .rcx = s16.regValue .rcx := m16.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl
  obtain ⟨_,_,_,u17,_,_,_,m17,v17,_⟩ := ClockRow.effects r17 row403745 rfl (fun _ _ => rfl)
  have rax17 : u17.regValue .rax = s17.regValue .rcx := m17.writes
  have rdi17 : u17.regValue .rdi = s17.regValue .rdi := m17.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl
  obtain ⟨_,_,_,u18,_,_,_,m18,v18,_⟩ := ClockRow.effects r18 row403748 rfl (fun _ _ => rfl)
  have rdx18 : u18.regValue .rdx = (imulWideResult (s18.regValue .rax) (s18.regValue .rdi)).2 := m18.writes.2
  have x18 : s18.regValue .rax = BitVec.ofNat 64 (killNs origin) := by
    rw [Receive.register_view v17 .rax, rax17, Receive.register_view v16 .rcx, rcx16, cv16]
  have y18 : s18.regValue .rdi = 0x112e0be826d694b3 := by
    rw [Receive.register_view v17 .rdi, rdi17, Receive.register_view v16 .rdi, rdi16]
  have d19 : s19.regValue .rdx =
      (imulWideResult (BitVec.ofNat 64 (killNs origin)) (0x112e0be826d694b3 : BitVec 64)).2 := by
    rw [Receive.register_view v18 .rdx, rdx18, x18, y18]
  obtain ⟨_,_,_,u23,_,_,_,m23,v23,_⟩ := ClockRow.effects r23 row403761 rfl (fun _ _ => rfl)
  have rsi23 : u23.regValue .rsi = s23.regValue .rdx := m23.writes
  have rdx23 : u23.regValue .rdx = s23.regValue .rdx := m23.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl
  obtain ⟨_,_,_,u24,_,_,_,m24,v24,_⟩ := ClockRow.effects r24 row403764 rfl (fun _ _ => rfl)
  have rsi24 : u24.regValue .rsi = s24.regValue .rsi := m24.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
  have rdx24 : u24.regValue .rdx = s24.regValue .rdx := m24.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl
  obtain ⟨_,_,_,u25,_,_,_,m25,v25,_⟩ := ClockRow.effects r25 row40376b rfl (fun _ _ => rfl)
  have rax25 : u25.regValue .rax = s25.regValue .rdx := m25.writes
  have rsi25 : u25.regValue .rsi = s25.regValue .rsi := m25.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
  obtain ⟨_,_,_,u26,_,_,_,m26,v26,_⟩ := ClockRow.effects r26 row40376e rfl (fun _ _ => rfl)
  have rax26 : u26.regValue .rax = s26.regValue .rax >>> 63 := m26.writes
  have rsi26 : u26.regValue .rsi = s26.regValue .rsi := m26.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
  obtain ⟨_,_,_,u27,_,_,_,m27,v27,_⟩ := ClockRow.effects r27 row403772 rfl (fun _ _ => rfl)
  have rsi27 : u27.regValue .rsi = (s27.regValue .rsi).sshiftRight 26 := m27.writes
  have rax27 : u27.regValue .rax = s27.regValue .rax := m27.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  obtain ⟨_,_,_,u28,_,_,_,m28,v28,_⟩ := ClockRow.effects r28 row403776 rfl (fun _ _ => rfl)
  have rsi28 : u28.regValue .rsi = s28.regValue .rsi + s28.regValue .rax := m28.writes
  have dsi : s27.regValue .rsi = s19.regValue .rdx := by
    rw [Receive.register_view v26 .rsi, rsi26, Receive.register_view v25 .rsi, rsi25,
      Receive.register_view v24 .rsi, rsi24, Receive.register_view v23 .rsi, rsi23, keepD]
  have dax : s26.regValue .rax = s19.regValue .rdx := by
    rw [Receive.register_view v25 .rax, rax25, Receive.register_view v24 .rdx, rdx24,
      Receive.register_view v23 .rdx, rdx23, keepD]
  rw [Receive.register_view v28 .rsi, rsi28, Receive.register_view v27 .rsi, rsi27,
    Receive.register_view v27 .rax, rax27, Receive.register_view v26 .rax, rax26, dsi, dax, d19]
  exact magic _ bound

/-- Rows 29 and 30: `imul rax, rsi, 10^9` and `sub rcx, rax` leave the remainder in RCX. -/
private theorem rem_of_rows {origin t} (trace : ClockRows origin 31 t)
    (offset : origin.regValue .r15 = 499700) :
    t.regValue .rcx = BitVec.ofNat 64 (killNs origin % 1000000000) := by
  obtain ⟨s30,p30,r30⟩ := trace.last
  obtain ⟨s29,p29,r29⟩ := p30.last
  obtain ⟨qv, cv, bound⟩ := quot_of_rows p29 offset
  obtain ⟨_,_,_,u29,_,_,_,m29,v29,_⟩ := ClockRow.effects r29 row403779 rfl (fun _ _ => rfl)
  have rax29 : u29.regValue .rax = BitVec.ofInt 64 ((s29.regValue .rsi).toInt * 1000000000) := m29.writes
  have rcx29 : u29.regValue .rcx = s29.regValue .rcx := m29.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl
  obtain ⟨_,_,_,u30,_,_,_,m30,v30,_⟩ := ClockRow.effects r30 row403780 rfl (fun _ _ => rfl)
  have rcx30 : u30.regValue .rcx = s30.regValue .rcx - s30.regValue .rax := m30.writes
  rw [Receive.register_view v30 .rcx, rcx30, Receive.register_view v29 .rcx, rcx29,
    Receive.register_view v29 .rax, rax29, qv, cv]
  generalize killNs origin = n at bound ⊢
  have qi : (BitVec.ofNat 64 (n / 1000000000)).toInt = ((n / 1000000000 : Nat) : Int) := by
    rw [positive _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [qi, show ((n / 1000000000 : Nat) : Int) * 1000000000 = ((n / 1000000000 * 1000000000 : Nat) : Int) by omega,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- RSI at the store 0x40378c and RCX at the store 0x403794. -/
private theorem stamp_regs {origin t34 t35} (p34 : ClockRows origin 34 t34) (p35 : ClockRows origin 35 t35)
    (offset : origin.regValue .r15 = 499700) :
    t34.regValue .rsi = BitVec.ofNat 64 (killNs origin / 1000000000) ∧
      t35.regValue .rcx = BitVec.ofNat 64 (killNs origin % 1000000000) := by
  obtain ⟨s29, p29, keepS⟩ := keptAlong p34 29 (by decide) .rsi (freeOf (by decide +kernel))
  obtain ⟨s31, p31, keepC⟩ := keptAlong p35 31 (by decide) .rcx (freeOf (by decide +kernel))
  exact ⟨keepS.trans (quot_of_rows p29 offset).1, keepC.trans (rem_of_rows p31 offset)⟩

-- Adapted from Census/Prov/ClockReadChecks.lean (`phaseRsp`, private there).
private theorem phaseRsp {h s w} (inv : Invariant installed h s w) (on : Control.selected s)
    (lo : 0x4011b1 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (inv.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext on.1 on.2) (.inl (show 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4 from
      ⟨lo, hi⟩)))

/-- The two stores: at the test 0x40379c the words at 0x447b30 and 0x447b38 are the quotient and
the remainder of the kill deadline. -/
private theorem stamp_words {origin t} (trace : ClockRows origin 36 t)
    (offset : origin.regValue .r15 = 499700) {h : List Edge} (mt : Control.MachineControl h t)
    (selt : Control.selected t) :
    memLoad t.external 0x447b30 64 = BitVec.ofNat 64 (killNs origin / 1000000000) ∧
      memLoad t.external 0x447b38 64 = BitVec.ofNat 64 (killNs origin % 1000000000) := by
  obtain ⟨s35, p35, r35⟩ := trace.last
  obtain ⟨s34, p34, r34⟩ := p35.last
  obtain ⟨rsi34, rcx35⟩ := stamp_regs p34 p35 offset
  obtain ⟨_, w34, i34, u34, es34, inv34, on34, ip34, run34, _, view34⟩ := r34
  obtain ⟨_, w35, i35, u35, es35, inv35, on35, ip35, run35, _, view35⟩ := r35
  have pc34 : s34.RIP = 0x40378c := ip34.trans (by decide +kernel)
  have pc35 : s35.RIP = 0x403794 := ip35.trans (by decide +kernel)
  have st34 := (row40378c.step inv34.endpoint.refined.machine on34 pc34 run34).1.writes
  change memLoad u34.external (s34.regValue .rsp + 0x160) 64 = s34.regValue .rsi at st34
  rw [phaseRsp inv34 on34 (by rw [pc34]; decide) (by rw [pc34]; decide),
    show (0x4479d0 : BitVec 64) + 0x160 = 0x447b30 by decide] at st34
  have st35 := (row403794.step inv35.endpoint.refined.machine on35 pc35 run35).1.writes
  change memLoad u35.external (s35.regValue .rsp + 0x168) 64 = s35.regValue .rcx at st35
  rw [phaseRsp inv35 on35 (by rw [pc35]; decide) (by rw [pc35]; decide),
    show (0x4479d0 : BitVec 64) + 0x168 = 0x447b38 by decide] at st35
  refine ⟨?_, ?_⟩
  · have low : memLoad t.external 0x447b30 64 = memLoad s35.external 0x447b30 64 := by
      apply Receive.memLoad_of_gateByte_eq inv35.endpoint.refined.machine on35 mt selt
        (by decide) (by decide) (by decide)
      intro k small
      change k < 8 at small
      refine (Receive.byte_view view35 _).trans
        ((WriteCensus.W4011a0P09.write403794 inv35 on35 pc35 run35).1 _ ?_)
      rintro ⟨j, lt, eq⟩
      change j < 8 at lt
      change 0x447b30 + k = ((0x447b38 : BitVec 64) + BitVec.ofNat 64 j).toNat at eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)] at eq
      change 0x447b30 + k = (0x447b38 + j) % 2^64 at eq
      rw [Nat.mod_eq_of_lt (by omega)] at eq
      omega
    rw [low, viewWords view34 0x447b30, st34, rsi34]
  · rw [viewWords view35 0x447b38, st35, rcx35]

/-! ## The clock words are kept along the walk -/

/-- Writes of the census below the clock words (none, or a constant region ending below them). -/
private def clearOfSample : WriteCensus.WriteKind → Bool
  | .none => true
  | .const base width => decide (base.toNat + width ≤ 0x447bb0)
  | _ => false

private def sampleRows := WriteCensus.W4011a0P09.entries.filter (fun p => clearOfSample p.2)

/-- Adapted from `spillRow` (`Pid1Prov/ForkConfigSpill.lean`) for the bytes at and above 0x447bb0. -/
private theorem sampleRow {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (member : s.RIP.toNat ∈ sampleRows.map (fun p => p.1.toNat))
    (run : Engine.step P s (.run i) = .next u es) {a : Nat} (lo : 0x447bb0 ≤ a) :
    Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨⟨pc,kind⟩,row,pos⟩ := List.mem_map.mp member
  obtain ⟨inTable,checked⟩ := List.mem_filter.mp row
  apply ((WriteCensus.W4011a0P09.write_region _ inTable) inv on (BitVec.toNat_inj.mp pos.symm) run).1
  cases kind with
  | const base width =>
    have fit := of_decide_eq_true checked
    rintro ⟨j,small,rfl⟩
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega)] at lo
    omega
  | _ => simp_all [clearOfSample,WriteCensus.WriteKind.MayWrite]

/-- Adapted from `configSpill_after_clockRows` (`Pid1Prov/ForkConfigSpill.lean`) for the bytes at and
above 0x447bb0. -/
private theorem sample_after_rows {start t j} (rows : ClockRows start j t) (bound : j ≤ clockPath.steps)
    {a : Nat} (lo : 0x447bb0 ≤ a) : Control.gateByte t a = Control.gateByte start a := by
  induction rows with
  | nil => rfl
  | @snoc j t u prior row ih =>
    obtain ⟨_,_,_,_,_,before,on,ip,ran,_,view⟩ := row
    have check : ∀ k : Fin clockPath.steps,
        (clockPath.pc k.val).toNat ∈ sampleRows.map (fun p => p.1.toNat) := by decide +kernel
    exact (Receive.byte_view view a).trans
      ((sampleRow before on (ip ▸ check ⟨j,by omega⟩) ran lo).trans (ih (by omega)))

/-! ## The walk from the clock continuation to the test 0x40379c -/

-- Adapted from the private `followed` (`Census/Prov/ClockExecution.lean`).
private theorem followed {s t u : KernelState} (a : SameProcessView s t) (b : SameProcessView t u) :
    SameProcessView s u := by
  refine ⟨?_,b.current.trans a.current,b.tasks.trans a.tasks,b.processes.trans a.processes,
    b.spaces.trans a.spaces,b.backing.trans a.backing⟩
  calc
    u = {t with external := u.external} := b.cpu
    _ = {s with external := u.external} := by rw [a.cpu]

-- Adapted from the private `ClockRows.passive` (`Census/Prov/ClockExecution.lean`).
private theorem passive {start j s t} (steps : ClockRows start j s) (pos : 0 < j)
    (view : SameProcessView s t) : ClockRows start j t := by
  cases steps with
  | nil => omega
  | snoc prev row =>
    obtain ⟨h,w,i,after,es,inv,sel,pc,run,dst,old⟩ := row
    exact .snoc prev ⟨h,w,i,after,es,inv,sel,pc,run,dst,followed old view⟩

/-- Adapted from `clockRows_at_forkCall` (`Census/Prov/ClockExecution.lean`), cut two rows earlier at
the test 0x40379c. -/
private theorem clockRows_at_test {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (cut : parentAt s 0x40379c) : ∃ start, ClockOrigin start h ∧ ClockRows start 36 s := by
  let F := fun j h t => 0 < j ∧ ∃ start, ClockOrigin start h ∧ ClockRows start j t
  have full : Solo pid1 s ∧ F 36 h s := by
    apply quietField_of_arrivals (b := clockPath) PriorTransfers
      (fun {h e} old {pre x tail} split => old (pre := pre) (post := tail ++ [e]) (by simp [split]))
      (fun prior reach => prior.noExceptional reach (by unfold ProtectedInterior; decide +kernel) (by decide +kernel))
      (by decide +kernel) (fun prior sel pc => dispatcher_solo prior.endpoint sel (by rw [pc]; decide +kernel))
      F _ _ past inv (k := 36) (by decide) (by decide) cut
    · intro j pre e view nc ns old
      obtain ⟨pos,start,origin,steps⟩ := old
      exact ⟨pos,start,origin.snoc e ⟨nc,ns⟩,passive steps pos view⟩
    · intro j pre t v i u es before on ip prev ran dst
      have tabs := ((privconst% ProvableZdr.Gate.Census.Prov.ClockForkEvidence
        ProvableZdr.Gate.Proof.Census.Prov.rowState) j before on ip ran).1
      have silent : u.external.drivers.nsmRequests = t.external.drivers.nsmRequests := tabs.project (fun k => k.drivers.nsmRequests) (fun _ _ => rfl)
      have sel : Control.selected u := by unfold Control.selected; rw [tabs]; exact on
      have row : ClockRow j.val t u := ⟨pre,v,i,u,es,before,on,ip,ran,
        (parentAt_selected_eq sel dst).symm,SameProcessView.refl _⟩
      refine ⟨tabs,Nat.zero_lt_succ _,?_⟩
      by_cases first : j.val = 0
      · rw [first] at ip row ⊢
        exact ⟨t,⟨pre,_,[],rfl,rfl,on,ip,fun x hx => List.mem_singleton.mp hx ▸ ⟨rfl,silent⟩⟩,.snoc .nil row⟩
      · obtain ⟨_,start,origin,steps⟩ := prev (Nat.pos_of_ne_zero first)
        exact ⟨start,origin.snoc _ ⟨rfl,silent⟩,.snoc steps row⟩
  exact full.2.2

/-! ## Words, bytes and timespecs -/

-- Adapted from Pid1Prov/ClockSampleWords.lean (`little64`, private there).
private theorem little64 (w : BitVec 64) : little (littleBytes 8 w.toNat) = w.toNat := by
  let bytes := (List.range 8).map (storedByte w)
  have len : bytes.length = 8 := by simp [bytes]
  have decoded : bytes.foldr (fun b acc => acc*256+b.toNat) 0 = w.toNat := by
    let b := storedByte w
    change [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7].foldr _ _ = w.toNat
    simp only [List.foldr_cons,List.foldr_nil,b,storedByte,Nat.shiftRight_eq_div_pow,
      UInt8.toNat_ofNat',Nat.reduceMul,Nat.reducePow]
    have cap := w.isLt
    omega
  have fmt : littleBytes 8 w.toNat = octets bytes := by
    simpa only [decoded] using Crypto.littleBytes_of_fold bytes len
  rw [fmt,little,Contracts.Attempt.toList_octets]
  simpa only [Nat.add_comm,Nat.mul_comm] using decoded

-- Adapted from Pid1Prov/ClockSampleWords.lean (`bssWord`, private there).
private theorem bssWord {h s w} (inv : Invariant installed h s w) (on : Control.selected s) (a : BitVec 64)
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x554728) :
    bytesAt s a.toNat (littleBytes 8 (memLoad s.external a 64).toNat) := by
  apply StoredWord.frame (small := (memLoad s.external a 64).isLt) _ inv on
  intro j bound
  simpa using Receive.weights_bss_word_byte inv.endpoint.refined.machine on a (memLoad s.external a 64) rfl j bound
    (by omega) (by omega)

private theorem stampBytes {h s w} (inv : Invariant installed h s w) (on : Control.selected s) :
    bytesAt s 0x447b30 (littleBytes 8 (memLoad s.external 0x447b30 64).toNat ++
      littleBytes 8 (memLoad s.external 0x447b38 64).toNat) := by
  have x : bytesAt s 0x447b30 (littleBytes 8 (memLoad s.external 0x447b30 64).toNat) :=
    bssWord inv on 0x447b30 (by decide) (by decide)
  have y : bytesAt s (0x447b30 + (littleBytes 8 (memLoad s.external 0x447b30 64).toNat).size)
      (littleBytes 8 (memLoad s.external 0x447b38 64).toNat) := by
    rw [Crypto.littleBytes_size]
    exact bssWord inv on 0x447b38 (by decide) (by decide)
  exact Receive.bytesAt_append x y

private theorem sampleBytes {h s w} (inv : Invariant installed h s w) (on : Control.selected s) :
    bytesAt s 0x447bb0 (littleBytes 8 (memLoad s.external 0x447bb0 64).toNat ++
      littleBytes 8 (memLoad s.external 0x447bb8 64).toNat) := by
  have x : bytesAt s 0x447bb0 (littleBytes 8 (memLoad s.external 0x447bb0 64).toNat) :=
    bssWord inv on 0x447bb0 (by decide) (by decide)
  have y : bytesAt s (0x447bb0 + (littleBytes 8 (memLoad s.external 0x447bb0 64).toNat).size)
      (littleBytes 8 (memLoad s.external 0x447bb8 64).toNat) := by
    rw [Crypto.littleBytes_size]
    exact bssWord inv on 0x447bb8 (by decide) (by decide)
  exact Receive.bytesAt_append x y

/-- Adapted from the decoding half of `timespec_of_clock_words` (`Pid1Prov/ClockSampleWords.lean`),
for any address and words. -/
private theorem timespec_of_bytes {s : KernelState} (ptr : BitVec 64) (sec ns : BitVec 64)
    (both : bytesAt s ptr.toNat (littleBytes 8 sec.toNat ++ littleBytes 8 ns.toNat))
    (seconds : sec.toNat < 2^63) (nanos : ns.toNat < 1000000000) :
    timespec s ptr = some (sec.toNat * 1000000000 + ns.toNat) := by
  let low := littleBytes 8 sec.toNat
  let high := littleBytes 8 ns.toNat
  have szL : low.size = 8 := Crypto.littleBytes_size _
  have szH : high.size = 8 := Crypto.littleBytes_size _
  unfold bytesAt at both
  rw [ByteArray.size_append,szL,szH] at both
  unfold timespec
  change (do let bytes ← memory s pid1 ptr.toNat (8+8)
             let a := little (bytes.extract 0 8)
             let b := little (bytes.extract 8 16)
             guard (a < 2^63 && b < 1000000000)
             return a*1000000000+b) = some (sec.toNat*1000000000+ns.toNat)
  rw [both]
  have first : little ((low ++ high).extract 0 8) = sec.toNat := by
    rw [ByteArray.extract_append_eq_left szL.symm]; exact little64 sec
  have second : little ((low ++ high).extract 8 16) = ns.toNat := by
    rw [ByteArray.extract_append_eq_right szL.symm (show 16 = low.size+high.size by rw [szL,szH])]
    exact little64 ns
  change (do guard (little ((low ++ high).extract 0 8) < 2^63 && little ((low ++ high).extract 8 16) < 1000000000)
             return little ((low ++ high).extract 0 8)*1000000000+little ((low ++ high).extract 8 16) : Option Nat) = _
  rw [first,second]
  have ok : (sec.toNat < 2^63 && ns.toNat < 1000000000) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true seconds,decide_eq_true nanos⟩
  rw [ok]
  rfl

private theorem killAt_of {t k r : Nat} (eq : requestDeadlines t 500000 = some (k, r)) :
    k = t + 499700000000 := by
  unfold requestDeadlines at eq
  by_cases g : (t + (500000 - 300) * 1000000 ≤ ktimeMax && t + (500000 + 200) * 1000000 ≤ ktimeMax) = true
  · simp only [g] at eq
    cases eq
    rfl
  · simp only [Bool.not_eq_true] at g
    simp [g, guard, failure, Alternative.failure, Option.bind] at eq

/-! ## The bytes row -/

/-- From the test 0x40379c through the fork, the three closes and the sleep loop with the
wrappers, nothing PID 1 does writes the stamp 0x447b30..0x447b40 or the clock words
0x447bb0..0x447bc0. -/
def sleepBytes : Row where
  anchors := [⟨0x40379c, 0x40379c, []⟩]
  live := [⟨0x40379f, 0x403852, []⟩, ⟨0x400200, 0x400216, [0x4037a5]⟩,
    ⟨0x400220, 0x400234, [0x4037d9]⟩, ⟨0x400220, 0x400234, [0x4037fd]⟩,
    ⟨0x400220, 0x400234, [0x403821]⟩, ⟨0x400330, 0x40034b, [0x403849]⟩]
  bytes := [(0x447b30, 0x447b40), (0x447bb0, 0x447bc0)]

theorem sleepBytes_closed : sleepBytes.closed = true := by decide +kernel

private theorem span_number {h s w task entry} (_inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (saved : Saved task.phase entry) {p : Span}
    (on : onSpan h (Pid1Prov.savedIssueContext entry) p) {n : Nat}
    (only : ∀ x ∈ Coverage.syscallRows, p.lo ≤ x.1 → x.1 ≤ p.hi → x.2 = n) :
    (Engine.syscallNumber entry.context).toNat = n :=
  only _ (Pid1Entries.Phase.saved_row src.machine found
    (saved.elim Or.inl (fun b => Or.inr (Or.inl b)))) on.1 on.2.1

/-- A wrapper span: the saved call's own copy-out misses the bytes, pending or blocked. -/
private theorem wrapper_misses {r : Row} {p : Span}
    (disjoint : ∀ {h s w task entry}, Invariant installed h s w → SourceFacts h s →
      s.external.task? pid1 = some task →
      Saved task.phase entry → onSpan h (Pid1Prov.savedIssueContext entry) p →
      AvoidRel.SyscallWriteDisjoint r.Q s.external (Engine.syscallNumber entry.context)
        (Engine.syscallArguments entry.context))
    (crypto : Pid1Entries.Phase.noCrypto p = true) : KillSrc.CallMissesZ (fun h s => SourceFacts h s) r p where
  pending := fun inv src _ _ call on => by
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact disjoint inv src found (Or.inl phase) on
  blocked := fun inv src parts _ task entry wait found phase on =>
    Extra.KernelStop.ParentWaitArgs.writeDisjoint
      ((parts.stop.blocked pid1 task entry wait found phase (Or.inl rfl)).2.2.2 rfl)
      (disjoint inv src found (Or.inr ⟨wait, phase⟩) on)
  crypto := fun _ _ _ _ call on => (Pid1Entries.Phase.crypto_off crypto call on).elim

/-- A saved call issued in the sleep wrapper under 0x403849 is `clock_nanosleep` with
TIMER_ABSTIME (the route of `sleepSite_of`, with the CALL chain in place of `NotOtherSleep`). -/
theorem sleep_args {h s w task entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (saved : Saved task.phase entry)
    (on : onSpan h (Pid1Prov.savedIssueContext entry) ⟨0x400330, 0x40034b, [0x403849]⟩) :
    (Engine.syscallNumber entry.context).toNat = 230 ∧ (Engine.syscallArguments entry.context).arg2 = 1 := by
  have mi := src.machine
  have row := Pid1Entries.Phase.saved_row mi found (saved.elim Or.inl (fun b => Or.inr (Or.inl b)))
  have both := (by decide +kernel : ∀ x ∈ Coverage.syscallRows, 0x400330 ≤ x.1 → x.1 ≤ 0x40034b →
    x.1 = 0x400349 ∧ x.2 = 230) _ row on.1 on.2.1
  refine ⟨both.2, ?_⟩
  have measured : Coverage.MeasuredEntry entry := by
    rcases saved with p | ⟨wait, p⟩
    · exact mi.pid1Ctx.pending found p
    · exact mi.pid1Ctx.blocked found p
  obtain ⟨site, ret, regs, _⟩ := measured
  have siteEq : site = 0x400349 := by
    have rip : (Pid1Prov.savedIssueContext entry).RIP = site := by
      show BitVec.sub entry.returnPoint.rip 2 = site
      rw [ret]
      show site + 2 - 2 = site
      exact BitVec.add_sub_cancel site 2
    exact BitVec.eq_of_toNat_eq (by rw [← rip]; exact both.1)
  obtain ⟨pre, first, rest, span⟩ := Contracts.Reply.entry_interval inv.reached ⟨task, found, saved⟩
  obtain ⟨v, prior⟩ := inv_split inv span.split
  have srcP : SourceFacts pre first.before := src_prefix src span.split
  obtain ⟨ip, record, origin⟩ := span.issuedSaved prior srcP.machine
  have eq : ip = site := (BitVec.add_left_inj (2 : BitVec 64)).mp (origin.symm.trans ret)
  obtain ⟨inputs, run, selected, pc⟩ := parentInstruction_source record
  have atSleep : first.before.RIP = 0x400349 := pc.trans (eq.trans siteEq)
  obtain ⟨actual, en, row', phase', issued, _⟩ :=
    stepSpec_of_syscall (pc := 0x400349) (by decide +kernel) prior selected atSleep (run ▸ span.step)
  have args : Engine.syscallArguments entry.context =
      Engine.syscallArguments (LinuxUser.Machine.ThreadContext.capture first.before) := by
    obtain ⟨t, hit, pending | ⟨_, blocked⟩⟩ := span.after
    · cases Option.some.inj (row'.symm.trans hit)
      cases Task.Phase.syscall.inj (phase'.symm.trans pending)
      exact issued.arguments
    · cases Option.some.inj (row'.symm.trans hit)
      rw [phase'] at blocked
      cases blocked
  have stack := SleepSiteProof.stack_of_interval span atSleep
  have chain : [0x403849] <+: callSites pre := stack ▸ on.2.2
  have notOther : ¬ [0x400951] <+: callSites pre ∧ ¬ [0x400f56] <+: callSites pre := by
    obtain ⟨tl, htl⟩ := chain
    constructor <;>
    · rintro ⟨tl', htl'⟩
      rw [← htl] at htl'
      simp at htl'
  obtain ⟨_, _, si, _⟩ := SleepSiteProof.issue_args_src prior srcP selected atSleep notOther
  rw [args]
  exact si

private theorem sleepBytes_calls :
    ∀ p ∈ sleepBytes.live, KillSrc.CallMissesZ (fun h s => SourceFacts h s) sleepBytes p := by
  intro p mem
  simp only [sleepBytes, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact KillSrc.CallMisses.toZ (Pid1Entries.Phase.calls_quiet (by decide +kernel) (by decide +kernel)) _
  · refine wrapper_misses (fun inv src found saved on => ?_) (by decide +kernel)
    have nr := span_number inv src found saved on (n := 57) (by decide +kernel)
    simp only [AvoidRel.SyscallWriteDisjoint, nr]
    intro all
    obtain ⟨x, mem, lo, hi⟩ := all 0
    simp only [sleepBytes, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl <;> simp at lo
  all_goals first
    | (refine wrapper_misses (fun inv src found saved on => ?_) (by decide +kernel)
       have nr := span_number inv src found saved on (n := 3) (by decide +kernel)
       simp only [AvoidRel.SyscallWriteDisjoint, nr])
    | (refine wrapper_misses (fun inv src found saved on => ?_) (by decide +kernel)
       obtain ⟨nr, flags⟩ := sleep_args inv src found saved on
       simp only [AvoidRel.SyscallWriteDisjoint, nr]
       left
       rw [flags]
       decide)

theorem sleepBytes_holds_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    sleepBytes.Holds h s :=
  KillSrc.Row.holds_srcZ sleepBytes sleepBytes_closed (fun _ mem => by simp [sleepBytes] at mem)
    sleepBytes_calls (fun _ mem => by simp [sleepBytes] at mem) inv src

/-! ## Assembly -/

-- Adapted from the private `edge_step` (`Sub/ExecIsolation/SleepSite.lean`).
private theorem edge_step {h : List Edge} {s : KernelState} (reached : Reached installed h s) :
    ∀ e ∈ h, Engine.step P e.before e.decision = .next e.after e.events := by
  induction reached with
  | boot => simp
  | @snoc pre state d u es _ accepted previous =>
    intro e mem
    rcases List.mem_append.mp mem with early | final
    · exact previous e early
    · obtain rfl := List.mem_singleton.mp final
      exact accepted

-- Adapted from the private `anchor_pc` (`Sub/ExecIsolation/SleepSite.lean`).
private theorem anchor_pc {r : Row} {h0 : List Edge} {e0 : Edge} {pc : Nat}
    (anchors : r.anchors = [⟨pc, pc, []⟩]) (returns : r.returns = []) (anch : r.Anchored h0 e0) :
    e0.before.RIP.toNat = pc := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · rw [anchors, List.mem_singleton] at mem
    subst mem
    exact Nat.le_antisymm hi lo
  · rw [returns] at mem
    cases mem

end SleepTimespecProof

open SleepTimespecProof in
/-- `SleepTimespecAt` from the kill offset at the clock continuation and the sample in the clock
buffer at the sleep. -/
theorem sleepTimespec_at (offset : KillOffsetAtClockAt) (sample : SampleInBufferAt) :
    SleepSiteProof.SleepTimespecAt := by
  intro h s w task entry i q t killAt replyAt inv src saved chain act qt deadlines
  have mi := src.machine
  have carries : Coverage.Carries task.phase entry :=
    saved.saved.elim Or.inl (fun b => Or.inr (Or.inl b))
  have row := Pid1Entries.Phase.saved_row mi saved.found carries
  have rip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400349 :=
    (by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.2 = 230 → x.1 = 0x400349) _ row saved.number
  have here : Here s (Pid1Prov.savedIssueContext entry) := Or.inr ⟨task, entry, saved.found, carries, rfl⟩
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, dec, sel0, anch, _, bytes, _, _⟩ :=
    sleepBytes_holds_src inv src _ here ⟨⟨0x400330, 0x40034b, [0x403849]⟩, by simp [sleepBytes],
      by dsimp only; omega, by dsimp only; omega, chain⟩
  have pc0 : e0.before.RIP = 0x40379c := BitVec.eq_of_toNat_eq (anchor_pc rfl rfl anch)
  have cut : parentAt e0.before 0x40379c := ⟨_, Control.activeContext sel0.1 sel0.2, pc0⟩
  have src0 : SourceFacts h0 e0.before := src_prefix src split
  obtain ⟨start, origin, rows⟩ := clockRows_at_test inv0 src0.extra.transfers cut
  obtain ⟨pre, eo, tail, splitO, was, onO, ipO, _⟩ := origin
  obtain ⟨vo, archO⟩ := inv0.prefix pre.length eo (by simp [splitO])
  have prior : Invariant installed pre start vo := by simpa [splitO, was] using archO
  have srcO : SourceFacts pre start := by
    rw [← was]; exact src_prefix src0 splitO
  have r15 := offset prior srcO onO ipO
  obtain ⟨wq, wr⟩ := stamp_words rows r15 inv0.endpoint.refined.machine sel0
  obtain ⟨s8, p8⟩ := rows.prefix 8 (by decide)
  obtain ⟨_, secs, nanos, _, _⟩ := clockInputs_of_rows p8
  obtain ⟨s16, p16⟩ := rows.prefix 16 (by decide)
  have bound := (kill_value p16 r15).2
  have step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events :=
    dec ▸ edge_step inv.reached e0 (by rw [split]; simp)
  have test : ∀ a, Control.gateByte e0.after a = Control.gateByte e0.before a := fun a =>
    (WriteCensus.W4011a0P09.write40379c inv0 sel0 pc0 step0).1 a (by simp [WriteCensus.WriteKind.MayWrite])
  have stampAt : bytesAt s (0x447b30 : BitVec 64).toNat
      (littleBytes 8 (memLoad e0.before.external 0x447b30 64).toNat ++
        littleBytes 8 (memLoad e0.before.external 0x447b38 64).toNat) := by
    apply Receive.bytesAt_of_gateByte inv.endpoint.refined.machine saved.found (stampBytes inv0 sel0)
    intro j small
    simp only [ByteArray.size_append, Crypto.littleBytes_size] at small
    rw [bytes _ ⟨(0x447b30, 0x447b40), by simp [sleepBytes], by dsimp only; omega, by dsimp only; omega⟩, test]
  have sampleAt : bytesAt s (0x447bb0 : BitVec 64).toNat
      (littleBytes 8 (memLoad start.external 0x447bb0 64).toNat ++
        littleBytes 8 (memLoad start.external 0x447bb8 64).toNat) := by
    apply Receive.bytesAt_of_gateByte inv.endpoint.refined.machine saved.found (sampleBytes prior onO)
    intro j small
    simp only [ByteArray.size_append, Crypto.littleBytes_size] at small
    rw [bytes _ ⟨(0x447bb0, 0x447bc0), by simp [sleepBytes], by dsimp only; omega, by dsimp only; omega⟩, test,
      sample_after_rows rows (by decide) (by omega)]
  have stampT := timespec_of_bytes 0x447b30 _ _ stampAt
    (by rw [wq, BitVec.toNat_ofNat]; omega) (by rw [wr, BitVec.toNat_ofNat]; omega)
  have sampleT := timespec_of_bytes 0x447bb0 _ _ sampleAt secs nanos
  obtain rfl := Option.some.inj ((sample inv src saved chain act qt).symm.trans sampleT)
  rw [Launch.monAt_lifetimeMs] at deadlines
  rw [killAt_of deadlines, stampT, wq, wr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  apply congrArg some
  rw [Nat.mod_eq_of_lt (show killNs start / 1000000000 < 2^64 by omega),
    Nat.mod_eq_of_lt (show killNs start % 1000000000 < 2^64 by omega), Nat.div_add_mod']
  rfl

namespace SleepTimespecProof

/-! ## The clock continuation of the sleep (for `SampleInBuffer`) -/

/-- An edge that reports a call of PID 1 completes or resumes the call saved in PID 1's task. -/
theorem call_saved {e : Edge} {c : Call} (call : e.call = some c) (tid : c.tid = pid1) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧ Saved task.phase entry ∧
      c.nr = (Engine.syscallNumber entry.context).toNat := by
  unfold Edge.call at call
  cases decision : e.decision <;>
    simp only [decision, bind, Option.bind, pure] at call <;> try contradiction
  · cases current : e.before.external.current with
    | none => simp [current] at call
    | some who =>
      cases pending : e.before.external.pendingSyscall? who with
      | none => simp [current, pending] at call
      | some caller =>
        simp only [current, pending, Option.some.injEq] at call
        subst call
        dsimp only at tid
        subst tid
        obtain ⟨_, found, phase⟩ := pendingSyscall_lookup caller
        exact ⟨caller.task, caller.entry, found, Or.inl phase, rfl⟩
  · rename_i who answers
    cases task : e.before.external.task? who with
    | none => simp [task] at call
    | some t =>
      cases phase : t.phase <;> simp only [task, phase, Option.some.injEq, reduceCtorEq] at call
      rename_i entry wait
      subst call
      dsimp only at tid
      subst tid
      exact ⟨t, entry, task, Or.inr ⟨wait, phase⟩, rfl⟩

private theorem syscall_reached : ∀ x ∈ Coverage.syscallRows, ReleasePC.reached x.1 = true := by
  decide +kernel

/-- A SYSCALL on a live or anchor position of `sleepBytes` is a fork, a close or the sleep. -/
private theorem sleepBytes_numbers : ∀ x ∈ Coverage.syscallRows, ∀ p ∈ sleepBytes.live ++ sleepBytes.anchors,
    p.lo ≤ x.1 → x.1 ≤ p.hi → x.2 = 57 ∨ x.2 = 3 ∨ x.2 = 230 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At PID 1's saved sleep under 0x403849: the clock continuation 0x4036e0 of this visit, where
`rax` is not negative and the clock buffer 0x447bb0 holds a valid timespec, which the buffer still
holds at the sleep; from there on PID 1's calls are the fork, the closes and the sleep. -/
theorem sleepOrigin_src {h : List Edge} {s : KernelState} {w : Cursor} {task : Task} {entry : SyscallEntry}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (saved : SavedCall h s task entry 230)
    (chain : [0x403849] <+: callSites h) :
    ∃ pre eo mid vo, h = pre ++ eo :: mid ∧ Invariant installed pre eo.before vo ∧
      Control.selected eo.before ∧ eo.before.RIP = 0x4036e0 ∧ (eo.before.regValue .rax).msb = false ∧
      timespec s 0x447bb0 = timespec eo.before 0x447bb0 ∧ (timespec eo.before 0x447bb0).isSome ∧
      ∀ x ∈ eo :: mid, ∀ c, x.call = some c → c.tid = pid1 → c.nr = 57 ∨ c.nr = 3 ∨ c.nr = 230 := by
  have mi := src.machine
  have carries : Coverage.Carries task.phase entry :=
    saved.saved.elim Or.inl (fun b => Or.inr (Or.inl b))
  have row := Pid1Entries.Phase.saved_row mi saved.found carries
  have rip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400349 :=
    (by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.2 = 230 → x.1 = 0x400349) _ row saved.number
  have here : Here s (Pid1Prov.savedIssueContext entry) := Or.inr ⟨task, entry, saved.found, carries, rfl⟩
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, dec, sel0, anch, _, bytes, live, _⟩ :=
    sleepBytes_holds_src inv src _ here ⟨⟨0x400330, 0x40034b, [0x403849]⟩, by simp [sleepBytes],
      by dsimp only; omega, by dsimp only; omega, chain⟩
  have pc0 : e0.before.RIP = 0x40379c := BitVec.eq_of_toNat_eq (anchor_pc rfl rfl anch)
  have cut : parentAt e0.before 0x40379c := ⟨_, Control.activeContext sel0.1 sel0.2, pc0⟩
  have src0 : SourceFacts h0 e0.before := src_prefix src split
  obtain ⟨start, origin, rows⟩ := clockRows_at_test inv0 src0.extra.transfers cut
  obtain ⟨pre, eo, tail, splitO, was, onO, ipO, quietO⟩ := origin
  obtain ⟨vo, archO⟩ := inv0.prefix pre.length eo (by simp [splitO])
  have prior : Invariant installed pre start vo := by simpa [splitO, was] using archO
  obtain ⟨s8, p8⟩ := rows.prefix 8 (by decide)
  obtain ⟨sign, secs, nanos⟩ := clockRanges_of_rows p8
  have step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events :=
    dec ▸ edge_step inv.reached e0 (by rw [split]; simp)
  have test : ∀ a, Control.gateByte e0.after a = Control.gateByte e0.before a := fun a =>
    (WriteCensus.W4011a0P09.write40379c inv0 sel0 pc0 step0).1 a (by simp [WriteCensus.WriteKind.MayWrite])
  have sampleAt : bytesAt s (0x447bb0 : BitVec 64).toNat
      (littleBytes 8 (memLoad start.external 0x447bb0 64).toNat ++
        littleBytes 8 (memLoad start.external 0x447bb8 64).toNat) := by
    apply Receive.bytesAt_of_gateByte inv.endpoint.refined.machine saved.found (sampleBytes prior onO)
    intro j small
    simp only [ByteArray.size_append, Crypto.littleBytes_size] at small
    rw [bytes _ ⟨(0x447bb0, 0x447bc0), by simp [sleepBytes], by dsimp only; omega, by dsimp only; omega⟩, test,
      sample_after_rows rows (by decide) (by omega)]
  have sampleT := timespec_of_bytes 0x447bb0 _ _ sampleAt secs nanos
  have startT := Pid1Prov.timespec_of_clock_words prior onO secs nanos
  subst was
  refine ⟨pre, eo, tail ++ e0 :: rest, vo, by simp [split, splitO], prior, onO, ipO, sign,
    sampleT.trans startT.symm, by rw [startT]; rfl, ?_⟩
  intro x mem c call tid
  have early : x ∈ eo :: tail ∨ x = e0 ∨ x ∈ rest := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl List.mem_cons_self
    rcases List.mem_append.mp mem with t | r
    · exact .inl (List.mem_cons_of_mem _ t)
    rcases List.mem_cons.mp r with rfl | r
    · exact .inr (.inl rfl)
    · exact .inr (.inr r)
  rcases early with old | rfl | late
  · rw [(quietO x old).1] at call
    cases call
  · simp [Edge.call, dec] at call
  · obtain ⟨preX, postX, restX⟩ := List.append_of_mem late
    obtain ⟨taskX, entryX, foundX, savedX, nrX⟩ := call_saved call tid
    have whole : h = (h0 ++ e0 :: preX) ++ x :: postX := by simp [split, restX]
    generalize h0 ++ e0 :: preX = front at whole
    have carriesX : Coverage.Carries taskX.phase entryX :=
      savedX.elim Or.inl (fun b => Or.inr (Or.inl b))
    have rowX := Pid1Entries.Phase.saved_row (src_prefix src whole).machine foundX carriesX
    have reached := syscall_reached _ rowX
    obtain ⟨p, mem, on⟩ := live preX x postX restX (Pid1Prov.savedIssueContext entryX)
      (Or.inr ⟨taskX, entryX, foundX, carriesX, rfl⟩) reached
    rw [nrX]
    exact sleepBytes_numbers _ rowX p mem on.1 on.2.1

end SleepTimespecProof

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
