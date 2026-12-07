import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.GateCleanupLoad
import ProvableZdr.Gate.Proof.Sub.Port.JumpExact
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.HeadFrames

/-! # Pointer loads of the comparisons and `bstr_max`

`loadResidue_f_406720_guard`, `loadResidue_f_406820_guard` and `loadResidue_f_406310_guard`, with
the statements `PointerLoadsB` uses for these three functions. This module does not import
`PointerLoadsB`.

## `memcmp` (`f_406720`)

The only caller is the indirect CALL at `0x4031bd`, with `rdi = r14 = 0x4510c0`,
`rsi = rsp + 0x1e0 = 0x447bb0` and `rdx = 0x100`:
* `r14Row`: `r14 = 0x44e040 + 0x3080` from `lea 0x3080(%rbx),%r14` (`0x40136d`), across the crypto
  CALL `0x401398` and the memset CALL `0x40313f`, to `0x4031ba`;
* `call_args`: the three arguments at the CALL, from the three instructions before it;
* `argRow`: the arguments kept from the CALL to `0x40672f`;
* `loopRow`: `rsi = 0x4510c0`, `rdx = 0x447bb0`, `r8 = 0x100 & ~0xf` over the 16-byte loop;
* `r11Row` and `r11_le`: `r11 ≤ 0xf0` and `16 ∣ r11` in the loop body, by strong induction on the
  history. The anchors are the `xor %r11d,%r11d` and the back jump `jne` at `0x40677a`, which only
  stays on the row when taken, so `r11 ≠ r8 = 0x100` after the `add $0x10`.
The four loads read `[0x4510c0 + r11, +16)` and `[0x447bb0 + r11, +16)`.

## `compare_bytes` (`f_406820`)

`memcmp` calls it with `ecx = 0x100 & 0xf = 0`, so all eight loads are unreachable:
* `memRcx`: `rcx = 0x100` over the loop of `memcmp`;
* `joinRow` and `rcx_782`: `and $0xf,%ecx` at `0x406782` has two predecessors; the last anchor step
  of a register-free row is one of them, and no PID-1 instruction runs after it, so the context at
  `0x406782` is the one it left (`ctx_of_selected_idle`);
* `cmpRcx`: `rcx = 0` from there into `compare_bytes`;
* the four `je`s at `0x40682e`, `0x40686e`, `0x4068a6`, `0x4068e5` are taken (`zf_*`), and each
  guarded block is a row anchored at its `je` that the taken step leaves (`dead_of`).

## `bstr_max` (`f_406310`)

`mov %rsi,%r14` keeps the decoder pointer `0x447a50` across the CALL of `Dec::head`
(`HeadFrames.r14_out_at`); the three loads read `[0x447a50, 0x447a68)`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess
open CallSetup Census
open Sub.Kept Sub.Kept.SlotLoops

set_option maxRecDepth 100000

namespace LoadsCmp

local macro "ctxIdle" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
    ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ctx_of_selected_idle)

theorem condHolds_4 (f : StatusFlags) : condHolds 4 f = f.ZF := by cases f; rfl
theorem condHolds_5 (f : StatusFlags) : condHolds 5 f = !f.ZF := by cases f; rfl

/-- Copy of `Receive.cmpSpec_zf` (`LoadSym`). -/
theorem cmp_zf {n : Nat} (a b : BitVec n) : (cmpSpec a b).ZF = (a == b) := by
  unfold cmpSpec subSpec
  cases h : (a == b)
  · simp only [beq_eq_false_iff_ne] at h
    have hne : a - b ≠ 0#n := fun hz => by
      have h1 : a - b + b = 0#n + b := congrArg (· + b) hz
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact h h1
    simp [hne]
  · simp only [beq_iff_eq] at h
    subst h
    simp [BitVec.sub_self]

/-- `ownStep_keep` for a fast census row. -/
theorem ownStep_fast (row : FastEffectSite) {pc : Nat} (hpc : row.pc.toNat = pc)
    (rs : List X86.Syntax.Reg) (ok : regsOK (keepRow rs) pc = true)
    {E : KernelState → KernelState → Prop}
    (hE : ∀ {t u : KernelState} {bits}, (row.effect (attemptState t bits)).Holds t u → E t u) :
    OwnStep pc fun t u => E t u ∧ Keeps rs t u := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  have at_ : t.RIP = row.pc := BitVec.eq_of_toNat_eq (by rw [ip, hpc])
  obtain ⟨holds, _, ext⟩ := row.step inv.endpoint.refined.machine sel at_ st
  exact ⟨⟨by rw [ext]; exact sel.1, by rw [ext]; exact sel.2⟩, hE holds,
    own_regs (r := keepRow rs) ok inv sel ip st⟩

/-! ## Steps -/

theorem q136d : OwnStep 0x40136d fun t u => u.regValue .r14 = t.regValue .rbx + 0x3080 ∧ Keeps [] t u :=
  ownStep_keep F4011a0P00.row40136d rfl _ (by decide +kernel) fun hold => hold.writes
theorem q31ad : OwnStep 0x4031ad fun t u => u.regValue .rsi = t.regValue .rsp + 0x1e0 ∧
    Keeps [.r14] t u :=
  ownStep_fast F4011a0P07.row4031ad rfl _ (by decide +kernel) fun hold => hold.writes
theorem q31b5 : OwnStep 0x4031b5 fun t u => u.regValue .rdx = 0x100 ∧ Keeps [.rsi, .r14] t u :=
  ownStep_fast F4011a0P07.row4031b5 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q31ba : OwnStep 0x4031ba fun t u => u.regValue .rdi = t.regValue .r14 ∧
    Keeps [.rsi, .rdx] t u :=
  ownStep_fast F4011a0P07.row4031ba rfl _ (by decide +kernel) fun hold => hold.writes
theorem q672f : OwnStep 0x40672f fun t u => u.regValue .rcx = t.regValue .rdx ∧
    Keeps [.rdi, .rsi, .rdx] t u :=
  ownStep_keep F406720.row40672f rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6732 : OwnStep 0x406732 fun t u => u.regValue .rdx = t.regValue .rsi ∧
    Keeps [.rdi, .rsi, .rcx] t u :=
  ownStep_keep F406720.row406732 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6735 : OwnStep 0x406735 fun t u => u.regValue .rsi = t.regValue .rdi ∧
    Keeps [.rdx, .rcx] t u :=
  ownStep_keep F406720.row406735 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6738 : OwnStep 0x406738 fun t u => u.regValue .r8 = t.regValue .rcx ∧
    Keeps [.rsi, .rdx] t u :=
  ownStep_keep F406720.row406738 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q673b : OwnStep 0x40673b fun t u => u.regValue .r8 = t.regValue .r8 &&& 0xfffffffffffffff0 ∧
    Keeps [.rsi, .rdx] t u :=
  ownStep_keep F406720.row40673b rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6749 : OwnStep 0x406749 fun t u =>
    (∃ x : BitVec 32, u.regValue .r11 = (x ^^^ x).setWidth 64) ∧ Keeps [] t u :=
  ownStep_keep F406720.row406749 rfl _ (by decide +kernel) fun hold => ⟨_, hold.writes⟩
theorem q6773 : OwnStep 0x406773 fun t u => u.regValue .r11 = t.regValue .r11 + 0x10 ∧
    Keeps [.r8] t u :=
  ownStep_keep F406720.row406773 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6777 : OwnStep 0x406777 fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
    (cmpSpec (t.regValue .r8) (t.regValue .r11)).ZF ∧ Keeps [.r8, .r11] t u :=
  ownStep_keep F406720.row406777 rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
theorem q677f : OwnStep 0x40677f fun t u => u.RIP = 0x406782 ∧ Keeps [.rcx] t u :=
  ownStep_keep F406720.row40677f rfl _ (by decide +kernel) fun hold => hold.rip
theorem q6782 : OwnStep 0x406782 fun t u => u.RIP = 0x406785 ∧
    u.regValue .rcx = ((t.regValue .rcx).setWidth 32 &&& 0xf).setWidth 64 :=
  ownStep_of_row F406720.row406782 rfl fun hold => ⟨hold.rip, hold.writes⟩

theorem q6820 : OwnStep 0x406820 fun t u =>
    u.regValue .r9 = ((t.regValue .rcx).setWidth 32).setWidth 64 ∧ Keeps [] t u :=
  ownStep_keep F406820.row406820 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6823 : OwnStep 0x406823 fun t u =>
    u.regValue .r9 = ((t.regValue .r9).setWidth 32 &&& 0x18).setWidth 64 ∧ Keeps [] t u :=
  ownStep_keep F406820.row406823 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6827 : OwnStep 0x406827 fun t u => True ∧ Keeps [.r9] t u :=
  ownStep_keep F406820.row406827 rfl _ (by decide +kernel) fun _ => trivial
theorem q682b : OwnStep 0x40682b fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
    (t.regValue .r9 &&& t.regValue .r9 == 0) ∧ Keeps [] t u :=
  ownStep_keep F406820.row40682b rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
theorem q6860 : OwnStep 0x406860 fun t u =>
    u.regValue .r9 = ((t.regValue .rcx).setWidth 32).setWidth 64 ∧ Keeps [] t u :=
  ownStep_keep F406820.row406860 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6863 : OwnStep 0x406863 fun t u =>
    u.regValue .r9 = ((t.regValue .r9).setWidth 32 &&& 0x4).setWidth 64 ∧ Keeps [] t u :=
  ownStep_keep F406820.row406863 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6867 : OwnStep 0x406867 fun t u => True ∧ Keeps [.r9] t u :=
  ownStep_keep F406820.row406867 rfl _ (by decide +kernel) fun _ => trivial
theorem q686b : OwnStep 0x40686b fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
    (t.regValue .r9 &&& t.regValue .r9 == 0) ∧ Keeps [] t u :=
  ownStep_keep F406820.row40686b rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
theorem q689f : OwnStep 0x40689f fun t u =>
    u.regValue .r9 = ((t.regValue .rcx).setWidth 32).setWidth 64 ∧ Keeps [] t u :=
  ownStep_keep F406820.row40689f rfl _ (by decide +kernel) fun hold => hold.writes
theorem q68a2 : OwnStep 0x4068a2 fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
    ((t.regValue .r9).setWidth 32 &&& 0x2 == 0) ∧ Keeps [] t u :=
  ownStep_keep F406820.row4068a2 rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
theorem q68e2 : OwnStep 0x4068e2 fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
    ((t.regValue .rcx).setWidth 8 &&& 0x1 == 0) ∧ Keeps [] t u :=
  ownStep_keep F406820.row4068e2 rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1

theorem j673f : JccAt 0x40673f 0x406782 0x406741 4 :=
  jccAt_of (pc := 0x40673f) (target := 0x406782) 4 0x41 (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x673f 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
theorem j6771 : JccAt 0x406771 0x406790 0x406773 5 :=
  jccAt_of (pc := 0x406771) (target := 0x406790) 5 0x1d (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x6771 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
theorem j677a : JccAt 0x40677a 0x406750 0x40677c 5 :=
  jccAt_of (pc := 0x40677a) (target := 0x406750) 5 0xd4 (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x677a 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
theorem j682e : JccAt 0x40682e 0x406860 0x406830 4 :=
  jccAt_of (pc := 0x40682e) (target := 0x406860) 4 0x30 (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x682e 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
theorem j686e : JccAt 0x40686e 0x40689f 0x406870 4 :=
  jccAt_of (pc := 0x40686e) (target := 0x40689f) 4 0x2f (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x686e 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
theorem j68a6 : JccAt 0x4068a6 0x4068e0 0x4068a8 4 :=
  jccAt_of (pc := 0x4068a6) (target := 0x4068e0) 4 0x38 (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x68a6 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

theorem p31b5 : PrevOK (0x4031ad, 0x4031b5) = true := by decide +kernel
theorem p31ba : PrevOK (0x4031b5, 0x4031ba) = true := by decide +kernel
theorem p31bd : PrevOK (0x4031ba, 0x4031bd) = true := by decide +kernel
theorem p6732 : PrevOK (0x40672f, 0x406732) = true := by decide +kernel
theorem p6735 : PrevOK (0x406732, 0x406735) = true := by decide +kernel
theorem p6738 : PrevOK (0x406735, 0x406738) = true := by decide +kernel
theorem p673b : PrevOK (0x406738, 0x40673b) = true := by decide +kernel
theorem p6773 : PrevOK (0x406771, 0x406773) = true := by decide +kernel
theorem p6777 : PrevOK (0x406773, 0x406777) = true := by decide +kernel
theorem p677a : PrevOK (0x406777, 0x40677a) = true := by decide +kernel
theorem p6823 : PrevOK (0x406820, 0x406823) = true := by decide +kernel
theorem p6827 : PrevOK (0x406823, 0x406827) = true := by decide +kernel
theorem p682b : PrevOK (0x406827, 0x40682b) = true := by decide +kernel
theorem p682e : PrevOK (0x40682b, 0x40682e) = true := by decide +kernel
theorem p6863 : PrevOK (0x406860, 0x406863) = true := by decide +kernel
theorem p6867 : PrevOK (0x406863, 0x406867) = true := by decide +kernel
theorem p686b : PrevOK (0x406867, 0x40686b) = true := by decide +kernel
theorem p686e : PrevOK (0x40686b, 0x40686e) = true := by decide +kernel
theorem p68a2 : PrevOK (0x40689f, 0x4068a2) = true := by decide +kernel
theorem p68a6 : PrevOK (0x4068a2, 0x4068a6) = true := by decide +kernel
theorem p68e5 : PrevOK (0x4068e2, 0x4068e5) = true := by decide +kernel

/-! ## `memcmp`'s arguments -/

/-- `r14 = 0x4510c0` from `lea 0x3080(%rbx),%r14` to `mov %r14,%rdi` before the CALL. -/
def r14Row : Row where
  anchors := [Span.at 0x40136d]
  live := [⟨0x401374, 0x4013a2, []⟩, ⟨0x403111, 0x40311d, []⟩, ⟨0x40312d, 0x4031ba, []⟩,
    ⟨0x4066d0, 0x406714, [0x40313f]⟩]
  regs := [.r14]

set_option maxRecDepth 65536 in
theorem r14Row_closed : r14Row.closed = true := by kept_closed r14Row

theorem r14_at {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (l : 0x40312d ≤ st.RIP.toNat) (hh : st.RIP.toNat ≤ 0x4031ba) :
    st.regValue .r14 = 0x4510c0 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel r14Row r14Row_closed rfl rfl rfl rfl (p := ⟨0x40312d, 0x4031ba, []⟩)
      (by simp [r14Row]) (onSpan_of l hh)
  simp only [r14Row, List.mem_singleton] at amem
  subst amem
  have ip0 : e0.before.RIP.toNat = 0x40136d := anchor_pc rfl aon
  have rbx := rbx_session_at inv0 src0 sel0 (lo := 0x40133a) (hi := 0x4013a2) (by decide +kernel)
    (by rw [ip0]; decide) (by rw [ip0]; decide)
  obtain ⟨_, w, _⟩ := q136d.step inv0 sel0 ip0 step0
  rw [regs .r14 (by simp [r14Row]), w, rbx]
  rfl

/-- The three arguments at the CALL `0x4031bd`. -/
theorem call_args {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP.toNat = 0x4031bd) :
    st.regValue .rdi = 0x4510c0 ∧ st.regValue .rsi = 0x447bb0 ∧ st.regValue .rdx = 0x100 := by
  obtain ⟨_, x, _, _, hx, selx, ipx, invx, ⟨wx, kx⟩, capx⟩ :=
    prev_step_src inv src sel ip p31bd q31ba
  have srcx := src_prefix src hx
  have r14 := r14_at invx srcx selx (by rw [ipx]; decide) (by rw [ipx]; decide)
  obtain ⟨_, y, _, _, hy, sely, ipy, invy, ⟨wy, ky⟩, capy⟩ :=
    prev_step_src invx srcx selx ipx p31ba q31b5
  have srcy := src_prefix srcx hy
  obtain ⟨_, z, _, _, hz, selz, ipz, invz, ⟨wz, _⟩, capz⟩ :=
    prev_step_src invy srcy sely ipy p31b5 q31ad
  have srcz := src_prefix srcy hz
  have lea := phase_lea srcz selz (by rw [ipz]; decide) (reg := .rsi) (d := 0x1e0) wz
  refine ⟨?_, ?_, ?_⟩
  · rw [reg_of_cap capx, wx, r14]
  · rw [reg_of_cap capx, kx .rsi (by simp), reg_of_cap capy, ky .rsi (by simp), reg_of_cap capz,
      lea]
    rfl
  · rw [reg_of_cap capx, kx .rdx (by simp), reg_of_cap capy, wy]

/-- The arguments from the CALL to `mov %rdx,%rcx`. -/
def argRow : Row where
  anchors := [Span.at 0x4031bd]
  live := [⟨0x406720, 0x40672f, []⟩]
  regs := [.rdi, .rsi, .rdx]

set_option maxRecDepth 65536 in
theorem argRow_closed : argRow.closed = true := by kept_closed argRow

theorem arg_entry {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (l : 0x406720 ≤ st.RIP.toNat) (hh : st.RIP.toNat ≤ 0x40672f) :
    st.regValue .rdi = 0x4510c0 ∧ st.regValue .rsi = 0x447bb0 ∧ st.regValue .rdx = 0x100 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel argRow argRow_closed rfl rfl rfl rfl (p := ⟨0x406720, 0x40672f, []⟩)
      (by simp [argRow]) (onSpan_of l hh)
  simp only [argRow, List.mem_singleton] at amem
  subst amem
  have ip0 : e0.before.RIP.toNat = 0x4031bd := anchor_pc rfl aon
  obtain ⟨a1, a2, a3⟩ := call_args inv0 src0 sel0 ip0
  refine ⟨?_, ?_, ?_⟩
  · rw [regs .rdi (by simp [argRow]),
      keeps_step inv0 sel0 step0 (reg := .rdi) (by rw [ip0]; decide +kernel), a1]
  · rw [regs .rsi (by simp [argRow]),
      keeps_step inv0 sel0 step0 (reg := .rsi) (by rw [ip0]; decide +kernel), a2]
  · rw [regs .rdx (by simp [argRow]),
      keeps_step inv0 sel0 step0 (reg := .rdx) (by rw [ip0]; decide +kernel), a3]

/-! ## The 16-byte loop of `memcmp` -/

/-- The two pointers and the rounded length, from `and $-16,%r8` over the loop. -/
def loopRow : Row where
  anchors := [Span.at 0x40673b]
  live := [⟨0x40673f, 0x40677a, []⟩]
  regs := [.rsi, .rdx, .r8]

set_option maxRecDepth 65536 in
theorem loopRow_closed : loopRow.closed = true := by kept_closed loopRow

theorem loop_regs {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (l : 0x40673f ≤ st.RIP.toNat) (hh : st.RIP.toNat ≤ 0x40677a) :
    st.regValue .rsi = 0x4510c0 ∧ st.regValue .rdx = 0x447bb0 ∧ st.regValue .r8 = 0x100 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel loopRow loopRow_closed rfl rfl rfl rfl (p := ⟨0x40673f, 0x40677a, []⟩)
      (by simp [loopRow]) (onSpan_of l hh)
  simp only [loopRow, List.mem_singleton] at amem
  subst amem
  have ip0 : e0.before.RIP.toNat = 0x40673b := anchor_pc rfl aon
  obtain ⟨_, w8, k8⟩ := q673b.step inv0 sel0 ip0 step0
  obtain ⟨_, x, _, _, hx, selx, ipx, invx, ⟨wx, kx⟩, capx⟩ :=
    prev_step_src inv0 src0 sel0 ip0 p673b q6738
  have srcx := src_prefix src0 hx
  obtain ⟨_, y, _, _, hy, sely, ipy, invy, ⟨wy, ky⟩, capy⟩ :=
    prev_step_src invx srcx selx ipx p6738 q6735
  have srcy := src_prefix srcx hy
  obtain ⟨_, z, _, _, hz, selz, ipz, invz, ⟨wz, kz⟩, capz⟩ :=
    prev_step_src invy srcy sely ipy p6735 q6732
  have srcz := src_prefix srcy hz
  obtain ⟨_, v, _, _, hv, selv, ipv, invv, ⟨wv, kv⟩, capv⟩ :=
    prev_step_src invz srcz selz ipz p6732 q672f
  have srcv := src_prefix srcz hv
  obtain ⟨a1, a2, a3⟩ := arg_entry invv srcv selv (by rw [ipv]; decide) (by rw [ipv]; decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [regs .rsi (by simp [loopRow]), k8 .rsi (by simp), reg_of_cap capx, kx .rsi (by simp),
      reg_of_cap capy, wy, reg_of_cap capz, kz .rdi (by simp), reg_of_cap capv,
      kv .rdi (by simp), a1]
  · rw [regs .rdx (by simp [loopRow]), k8 .rdx (by simp), reg_of_cap capx, kx .rdx (by simp),
      reg_of_cap capy, ky .rdx (by simp), reg_of_cap capz, wz, reg_of_cap capv,
      kv .rsi (by simp), a2]
  · rw [regs .r8 (by simp [loopRow]), w8, reg_of_cap capx, wx, reg_of_cap capy, ky .rcx (by simp),
      reg_of_cap capz, kz .rcx (by simp), reg_of_cap capv, wv, a3]
    rfl

/-- `r11` from the `xor` or the taken back jump to the end of the loop body. -/
def r11Row : Row where
  anchors := [Span.at 0x406749, Span.at 0x40677a]
  live := [⟨0x40674c, 0x406771, []⟩]
  regs := [.r11]

set_option maxRecDepth 65536 in
theorem r11Row_closed : r11Row.closed = true := by kept_closed r11Row

/-- At the back jump: `r11` after the `add`, and the zero flag of `cmp %r11,%r8`. -/
theorem at_77a {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP.toNat = 0x40677a)
    (ih : ∀ {g t w'}, g.length < h.length → Invariant installed g t w' → SourceFacts g t →
      Control.selected t → t.RIP.toNat = 0x406771 →
      (t.regValue .r11).toNat ≤ 0xf0 ∧ (t.regValue .r11).toNat % 16 = 0) :
    (st.regValue .r11).toNat ≤ 0x100 ∧ (st.regValue .r11).toNat % 16 = 0 ∧
      (StatusFlags.ofRFLAGS st.RFLAGS).ZF = (cmpSpec (0x100 : BitVec 64) (st.regValue .r11)).ZF := by
  have r8 := (loop_regs inv src sel (by rw [ip]; decide) (by rw [ip]; decide)).2.2
  obtain ⟨px, x, _, _, hx, selx, ipx, invx, ⟨zx, kx⟩, capx⟩ :=
    prev_step_src inv src sel ip p677a q6777
  have srcx := src_prefix src hx
  obtain ⟨py, y, _, _, hy, sely, ipy, invy, ⟨wy, _⟩, capy⟩ :=
    prev_step_src invx srcx selx ipx p6777 q6773
  have srcy := src_prefix srcx hy
  obtain ⟨pz, z, _, _, hz, selz, ipz, invz, ⟨kz, _⟩, capz⟩ :=
    prev_step_src invy srcy sely ipy p6773 j6771
  have srcz := src_prefix srcy hz
  have lz : pz.length < h.length := by
    have a1 : px.length < h.length := by rw [hx]; simp
    have a2 : py.length < px.length := by rw [hy]; simp
    have a3 : pz.length < py.length := by rw [hz]; simp
    omega
  obtain ⟨b, m⟩ := ih lz invz srcz selz ipz
  have r11x : x.before.regValue .r11 = st.regValue .r11 := by
    rw [reg_of_cap capx, kx .r11 (by simp)]
  have r8x : x.before.regValue .r8 = 0x100 := by
    rw [← kx .r8 (by simp), ← reg_of_cap capx, r8]
  have r11eq : st.regValue .r11 = z.before.regValue .r11 + 0x10 := by
    rw [← r11x, reg_of_cap capy, wy, reg_of_cap capz, kz .r11]
  have tn : (st.regValue .r11).toNat = (z.before.regValue .r11).toNat + 16 := by
    rw [r11eq, BitVec.toNat_add]
    have c : (0x10 : BitVec 64).toNat = 16 := rfl
    rw [c, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  rw [flags_of_cap capx, zx, r8x, r11x]

/-- `r11 ≤ 0xf0` and `16 ∣ r11` in the loop body. -/
theorem r11_le : ∀ n {h st w}, h.length = n → Invariant installed h st w → SourceFacts h st →
    Control.selected st → 0x40674c ≤ st.RIP.toNat → st.RIP.toNat ≤ 0x406771 →
    (st.regValue .r11).toNat ≤ 0xf0 ∧ (st.regValue .r11).toNat % 16 = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro h st w len inv src sel l hh
  have on : ∃ p ∈ r11Row.live, onSpan h (ThreadContext.capture st) p :=
    ⟨_, by simp [r11Row], onSpan_of l hh⟩
  have holds := Row.holds_regs_src r11Row r11Row_closed (by simp [r11Row]) rfl
    (by simp [r11Row]) inv src
  obtain ⟨h0, e0, w0, rest, i0, hEq, inv0, dec, sel0, anchd, regs, _, stay, _⟩ :=
    holds _ (here_capture sel) on
  have src0 := src_prefix src hEq
  have step0 := PhaseSrc.anchor_step inv hEq dec
  have short : h0.length < n := by rw [← len, hEq]; simp
  have rs : st.regValue .r11 = e0.after.regValue .r11 := by
    rw [← capture_get]; exact regs .r11 (by simp [r11Row])
  obtain ⟨q, qmem, qon⟩ : ∃ q ∈ r11Row.anchors, onSpan h0 (ThreadContext.capture e0.before) q := by
    rcases anchd with ⟨_, q⟩ | ⟨q, qm, _⟩
    · exact q
    · simp [r11Row] at qm
  simp only [r11Row, List.mem_cons, List.mem_nil_iff, or_false] at qmem
  rcases qmem with rfl | rfl
  · -- `xor %r11d,%r11d`
    have ip0 : e0.before.RIP.toNat = 0x406749 := anchor_pc rfl qon
    obtain ⟨_, ⟨x, wx⟩, _⟩ := q6749.step inv0 sel0 ip0 step0
    rw [rs, wx, BitVec.xor_self]
    decide
  · -- the back jump, taken
    have ip0 : e0.before.RIP.toNat = 0x40677a := anchor_pc rfl qon
    obtain ⟨b, m, zf⟩ := at_77a inv0 src0 sel0 ip0 (fun {g t w'} lt invt srct selt ipt =>
      ih g.length (by omega) rfl invt srct selt (by rw [ipt]; decide) (by rw [ipt]; decide))
    obtain ⟨selU, keep, dest, tk, _⟩ := j677a.step inv0 sel0 ip0 step0
    have taken : e0.after.RIP.toNat = 0x406750 := by
      rcases dest with d | d
      · exact d
      · exfalso
        obtain ⟨_, p, pm, pon⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
          (by rw [d]; decide +kernel)
        exact not_on_of_all (by decide) d ⟨p, pm, pon⟩
    have c := tk taken
    rw [condHolds_5, zf, cmp_zf] at c
    rw [rs, keep .r11]
    have c' : (e0.before.regValue .r11).toNat ≠ 0x100 := fun e => by
      have q : e0.before.regValue .r11 = 0x100 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
      rw [q] at c
      exact absurd c (by decide)
    omega

/-! ## The loads of `memcmp` -/

def mcLoads : List Nat := [0x406750, 0x406754, 0x406759, 0x40675d]

def mcSrcs : List Nat := [0x40674c, 0x40677a, 0x406750, 0x406754, 0x406759]

set_option maxRecDepth 65536 in
private theorem rows_mc : All.allEntries.all (notInto mcSrcs mcLoads) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_mc : All.allEntries.all (contNotInto mcLoads) = true := by
  decide +kernel

/-- `rsi = 0x4510c0`, `rdx = 0x447bb0` and `r11 ≤ 0xf0` at the four loads. -/
theorem memcmp_at {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ mcLoads) :
    u.regValue .rsi = 0x4510c0 ∧ u.regValue .rdx = 0x447bb0 ∧ (u.regValue .r11).toNat ≤ 0xf0 := by
  have m := r.prev_of_into rows_mc conts_mc at_
  have inLoop : 0x40673f ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x40677a := by
    simp only [mcSrcs, List.mem_cons, List.mem_nil_iff, or_false] at m
    omega
  obtain ⟨si, dx, _⟩ := loop_regs r.inv r.src r.on inLoop.1 inLoop.2
  have bound : (u.regValue .r11).toNat ≤ 0xf0 ∧ u.regValue .rsi = s.regValue .rsi ∧
      u.regValue .rdx = s.regValue .rdx := by
    simp only [mcSrcs, List.mem_cons, List.mem_nil_iff, or_false] at m
    by_cases back : s.RIP.toNat = 0x40677a
    · obtain ⟨b, _, zf⟩ := at_77a r.inv r.src r.on back (fun {g t w'} _ invt srct selt ipt =>
        r11_le _ rfl invt srct selt (by rw [ipt]; decide) (by rw [ipt]; decide))
      obtain ⟨_, keep, dest, tk, _⟩ := j677a.step r.inv r.on back r.step
      have taken : u.RIP.toNat = 0x406750 := by
        rcases dest with d | d
        · exact d
        · rw [d] at at_; simp [mcLoads] at at_
      have c := tk taken
      rw [condHolds_5, zf, cmp_zf] at c
      have c' : (s.regValue .r11).toNat ≠ 0x100 := fun e => by
        have q : s.regValue .r11 = 0x100 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
        rw [q] at c
        exact absurd c (by decide)
      rw [keep .r11, keep .rsi, keep .rdx]
      exact ⟨by omega, rfl, rfl⟩
    · have body : 0x40674c ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x406759 := by omega
      have b := r11_le _ rfl r.inv r.src r.on body.1 (by omega)
      have keeps : ∀ reg ∈ [X86.Syntax.Reg.r11, .rsi, .rdx], u.regValue reg = s.regValue reg := by
        intro reg mem
        apply keeps_step r.inv r.on r.step
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
        rcases m with pc | pc | pc | pc | pc <;> rw [pc] <;>
          rcases mem with rfl | rfl | rfl <;> decide +kernel
      rw [keeps .r11 (by simp), keeps .rsi (by simp), keeps .rdx (by simp)]
      exact ⟨b.1, rfl, rfl⟩
  rw [bound.2.1, bound.2.2]
  exact ⟨si, dx, bound.1⟩

/-- `[B + r11 + d]`, 8 bytes, with `B` the base register's value and `r11 ≤ 0xf0`. -/
theorem mcLoad {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {b : BitVec 4} {d : Disp}
    {breg : X86.Syntax.Reg} {B L : Nat} {eff : KernelState → X86Proofs.Effect}
    (form : ∀ st : KernelState, AddrMode.addr (.sib b (some 11) 0 d) st (p + BitVec.ofNat 64 L) =
      st.regValue breg + (st.regValue .r11 <<< (0 : Nat)) + d.value)
    (base : u.regValue breg = BitVec.ofNat 64 B) (r11 : (u.regValue .r11).toNat ≤ 0xf0)
    (fits : decide (0x408000 ≤ B ∧ B + 0xf0 + d.value.toNat + 8 ≤ 0x554728) = true)
    (noMem : ∀ st : KernelState, ((eff st).components.all fun c => !c.isMem) = true) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataLoadPre p
        (fun s => AddrMode.addr (.sib b (some 11) 0 d) s (p + BitVec.ofNat 64 L)) 8))
      eff (attemptState t k.bits) (attemptState t k.bits).external := by
  have ok := of_decide_eq_true fits
  have facts := r.facts frame k
  rw [rip] at facts
  have sameB : (attemptState t k.bits).regValue breg = u.regValue breg := frame.regValue breg
  have sameI : (attemptState t k.bits).regValue .r11 = u.regValue .r11 := frame.regValue .r11
  have bsmall : B < 2 ^ 64 := by omega
  have e : (AddrMode.addr (.sib b (some 11) 0 d) (attemptState t k.bits)
      (p + BitVec.ofNat 64 L)).toNat = B + (u.regValue .r11).toNat + d.value.toNat := by
    rw [form, sameB, sameI, base, BitVec.shiftLeft_zero, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt bsmall, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact load_guard_of_read facts.rip (facts.read _ 8 (by rw [e]; omega) (by rw [e]; omega))
    (noMem _)

/-! ## `rcx` into `compare_bytes` -/

/-- `rcx = rdx = 0x100` over the 16-byte loop. -/
def memRcx : Row where
  anchors := [Span.at 0x40672f]
  live := [⟨0x406732, 0x40677f, []⟩]
  regs := [.rcx]

set_option maxRecDepth 65536 in
theorem memRcx_closed : memRcx.closed = true := by kept_closed memRcx

theorem rcx_mem {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (l : 0x406732 ≤ st.RIP.toNat) (hh : st.RIP.toNat ≤ 0x40677f) :
    st.regValue .rcx = 0x100 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel memRcx memRcx_closed rfl rfl rfl rfl (p := ⟨0x406732, 0x40677f, []⟩)
      (by simp [memRcx]) (onSpan_of l hh)
  simp only [memRcx, List.mem_singleton] at amem
  subst amem
  have ip0 : e0.before.RIP.toNat = 0x40672f := anchor_pc rfl aon
  obtain ⟨_, wc, _⟩ := q672f.step inv0 sel0 ip0 step0
  have args := arg_entry inv0 src0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)
  rw [regs .rcx (by simp [memRcx]), wc, args.2.2]

/-- The two predecessors of `and $0xf,%ecx`. -/
def joinRow : Row where
  anchors := [Span.at 0x40673f, Span.at 0x40677f]
  live := [Span.at 0x406782]

set_option maxRecDepth 65536 in
theorem joinRow_closed : joinRow.closed = true := by kept_closed joinRow

/-- `rcx = 0x100` at `and $0xf,%ecx`: the last step into it is one of its two predecessors, and
PID 1 runs no instruction after it. -/
theorem rcx_782 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP.toNat = 0x406782) : st.regValue .rcx = 0x100 := by
  have on : ∃ p ∈ joinRow.live, onSpan h (ThreadContext.capture st) p :=
    ⟨_, by simp [joinRow], on_at ip⟩
  have holds := Row.holds_regs_src joinRow joinRow_closed (by simp [joinRow]) rfl
    (by simp [joinRow]) inv src
  obtain ⟨h0, e1, w0, rest, i1, hEq, inv0, dec, sel0, anchd, _, _, stay, _⟩ :=
    holds _ (here_capture sel) on
  have src0 := src_prefix src hEq
  have step0 := PhaseSrc.anchor_step inv hEq dec
  obtain ⟨q, qmem, qon⟩ : ∃ q ∈ joinRow.anchors, onSpan h0 (ThreadContext.capture e1.before) q := by
    rcases anchd with ⟨_, q⟩ | ⟨q, qm, _⟩
    · exact q
    · simp [joinRow] at qm
  have info : Control.selected e1.after ∧ e1.after.regValue .rcx = 0x100 ∧
      e1.after.RIP.toNat = 0x406782 := by
    simp only [joinRow, List.mem_cons, List.mem_nil_iff, or_false] at qmem
    rcases qmem with rfl | rfl
    · have ip1 : e1.before.RIP.toNat = 0x40673f := anchor_pc rfl qon
      obtain ⟨selU, keep, dest, _, _⟩ := j673f.step inv0 sel0 ip1 step0
      have c := rcx_mem inv0 src0 sel0 (by rw [ip1]; decide) (by rw [ip1]; decide)
      refine ⟨selU, by rw [keep .rcx, c], ?_⟩
      rcases dest with d | d
      · exact d
      · exfalso
        obtain ⟨_, p, pm, pon⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
          (by rw [d]; decide +kernel)
        exact not_on_of_all (by decide) d ⟨p, pm, pon⟩
    · have ip1 : e1.before.RIP.toNat = 0x40677f := anchor_pc rfl qon
      obtain ⟨selU, rip, keep⟩ := q677f.step inv0 sel0 ip1 step0
      have c := rcx_mem inv0 src0 sel0 (by rw [ip1]; decide) (by rw [ip1]; decide)
      exact ⟨selU, by rw [keep .rcx (by simp), c], by rw [rip]; rfl⟩
  obtain ⟨selU, rcxU, ripU⟩ := info
  have idle : ∀ x ∈ rest, parentInstruction x = none := by
    cases hf : rest.filterMap parentInstruction with
    | nil => exact List.filterMap_eq_nil_iff.mp hf
    | cons pc more =>
      exfalso
      obtain ⟨i0, x, i2, hrest, q0, recx, _⟩ := List.filterMap_eq_cons_iff.mp hf
      obtain ⟨j, runx, selx, _⟩ := parentInstruction_source recx
      have cutX : h = (h0 ++ e1 :: i0) ++ x :: i2 := by rw [hEq, hrest]; simp
      obtain ⟨wX, invX⟩ := invSplit inv cutX
      have srcX := src_prefix src cutX
      have capX : ThreadContext.capture x.before = ThreadContext.capture e1.after :=
        ctxIdle Receive.pid1VisibleKept_closed srcX.prefixMachine invX (back := [])
          (by rw [List.append_nil]) selU q0 (last_segment invX.reached).2 selx
      have ipX : x.before.RIP.toNat = 0x406782 := by rw [rip_of_cap capX]; exact ripU
      have stepX : Engine.step P x.before (.run j) = .next x.after x.events := by
        have st := (last_segment (cutX ▸ inv.reached)).1
        rwa [runx] at st
      obtain ⟨selXA, ripXA, _⟩ := q6782.step invX selx ipX stepX
      obtain ⟨_, p, pm, pon⟩ := after_anchor_on (h0 := h0 ++ e1 :: i0) (e0 := x) (rest := i2)
        inv (here_capture sel) on cutX
        (fun pre y post e ctx' hr rc => by
          have := stay (i0 ++ x :: pre) y post (by rw [hrest, e]; simp) ctx' hr rc
          simpa [List.append_assoc] using this)
        selXA (by rw [ripXA]; decide +kernel)
      exact not_on_of_all (L := joinRow.live ++ joinRow.anchors) (pc := 0x406785) (by decide)
        (by show x.after.RIP.toNat = _; rw [ripXA]; rfl) ⟨p, pm, pon⟩
  have cap := ctxIdle Receive.pid1VisibleKept_closed src.prefixMachine inv (back := [])
    (by rw [List.append_nil]; exact hEq) selU idle (last_segment (hEq ▸ inv.reached)).2 sel
  rw [reg_of_cap cap .rcx, rcxU]

/-- `rcx = 0` from `and $0xf,%ecx` into `compare_bytes`, up to its last read of `ecx`. -/
def cmpRcx : Row where
  anchors := [Span.at 0x406782]
  live := [⟨0x406785, 0x406789, []⟩, ⟨0x406820, 0x4068e5, []⟩]
  regs := [.rcx]

set_option maxRecDepth 65536 in
theorem cmpRcx_closed : cmpRcx.closed = true := by kept_closed cmpRcx

theorem rcx_cmp {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (l : 0x406820 ≤ st.RIP.toNat) (hh : st.RIP.toNat ≤ 0x4068e5) :
    st.regValue .rcx = 0 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel cmpRcx cmpRcx_closed rfl rfl rfl rfl (p := ⟨0x406820, 0x4068e5, []⟩)
      (by simp [cmpRcx]) (onSpan_of l hh)
  simp only [cmpRcx, List.mem_singleton] at amem
  subst amem
  have ip0 : e0.before.RIP.toNat = 0x406782 := anchor_pc rfl aon
  obtain ⟨_, _, wc⟩ := q6782.step inv0 sel0 ip0 step0
  rw [regs .rcx (by simp [cmpRcx]), wc, rcx_782 inv0 src0 sel0 ip0]
  rfl

/-! ## The four `je`s of `compare_bytes` are taken -/

theorem zf_682e {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP.toNat = 0x40682e) :
    (StatusFlags.ofRFLAGS st.RFLAGS).ZF = true := by
  obtain ⟨_, x, _, _, hx, selx, ipx, invx, ⟨zx, _⟩, capx⟩ :=
    prev_step_src inv src sel ip p682e q682b
  have srcx := src_prefix src hx
  obtain ⟨_, y, _, _, hy, sely, ipy, invy, ⟨_, ky⟩, capy⟩ :=
    prev_step_src invx srcx selx ipx p682b q6827
  have srcy := src_prefix srcx hy
  obtain ⟨_, z, _, _, hz, selz, ipz, invz, ⟨wz, _⟩, capz⟩ :=
    prev_step_src invy srcy sely ipy p6827 q6823
  have srcz := src_prefix srcy hz
  obtain ⟨_, v, _, _, hv, selv, ipv, invv, ⟨wv, _⟩, capv⟩ :=
    prev_step_src invz srcz selz ipz p6823 q6820
  have srcv := src_prefix srcz hv
  have c := rcx_cmp invv srcv selv (by rw [ipv]; decide) (by rw [ipv]; decide)
  rw [flags_of_cap capx, zx, reg_of_cap capy, ky .r9 (by simp), reg_of_cap capz, wz,
    reg_of_cap capv, wv, c]
  rfl

theorem zf_686e {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP.toNat = 0x40686e) :
    (StatusFlags.ofRFLAGS st.RFLAGS).ZF = true := by
  obtain ⟨_, x, _, _, hx, selx, ipx, invx, ⟨zx, _⟩, capx⟩ :=
    prev_step_src inv src sel ip p686e q686b
  have srcx := src_prefix src hx
  obtain ⟨_, y, _, _, hy, sely, ipy, invy, ⟨_, ky⟩, capy⟩ :=
    prev_step_src invx srcx selx ipx p686b q6867
  have srcy := src_prefix srcx hy
  obtain ⟨_, z, _, _, hz, selz, ipz, invz, ⟨wz, _⟩, capz⟩ :=
    prev_step_src invy srcy sely ipy p6867 q6863
  have srcz := src_prefix srcy hz
  obtain ⟨_, v, _, _, hv, selv, ipv, invv, ⟨wv, _⟩, capv⟩ :=
    prev_step_src invz srcz selz ipz p6863 q6860
  have srcv := src_prefix srcz hv
  have c := rcx_cmp invv srcv selv (by rw [ipv]; decide) (by rw [ipv]; decide)
  rw [flags_of_cap capx, zx, reg_of_cap capy, ky .r9 (by simp), reg_of_cap capz, wz,
    reg_of_cap capv, wv, c]
  rfl

theorem zf_68a6 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP.toNat = 0x4068a6) :
    (StatusFlags.ofRFLAGS st.RFLAGS).ZF = true := by
  obtain ⟨_, x, _, _, hx, selx, ipx, invx, ⟨zx, _⟩, capx⟩ :=
    prev_step_src inv src sel ip p68a6 q68a2
  have srcx := src_prefix src hx
  obtain ⟨_, y, _, _, hy, sely, ipy, invy, ⟨wy, _⟩, capy⟩ :=
    prev_step_src invx srcx selx ipx p68a2 q689f
  have srcy := src_prefix srcx hy
  have c := rcx_cmp invy srcy sely (by rw [ipy]; decide) (by rw [ipy]; decide)
  rw [flags_of_cap capx, zx, reg_of_cap capy, wy, c]
  rfl

theorem zf_68e5 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP.toNat = 0x4068e5) :
    (StatusFlags.ofRFLAGS st.RFLAGS).ZF = true := by
  obtain ⟨_, x, _, _, hx, selx, ipx, invx, ⟨zx, _⟩, capx⟩ :=
    prev_step_src inv src sel ip p68e5 q68e2
  have srcx := src_prefix src hx
  have c := rcx_cmp invx srcx selx (by rw [ipx]; decide) (by rw [ipx]; decide)
  rw [flags_of_cap capx, zx, c]
  rfl

/-- The step from a jcc8 whose zero flag is set (`je`) goes to its target. -/
theorem je_taken {pc T F : Nat} (J : JccAt pc T F 4)
    (zf : ∀ {h st w}, Invariant installed h st w → SourceFacts h st → Control.selected st →
      st.RIP.toNat = pc → (StatusFlags.ofRFLAGS st.RFLAGS).ZF = true)
    {h st w i u es} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP.toNat = pc)
    (step : Engine.step P st (.run i) = .next u es) : Control.selected u ∧ u.RIP.toNat = T := by
  obtain ⟨selU, _, dest, _, fl⟩ := J.step inv sel ip step
  refine ⟨selU, ?_⟩
  rcases dest with d | d
  · exact d
  · have c := fl d
    rw [condHolds_4, zf inv src sel ip] at c
    cases c

private theorem chk68e5 : (JumpForm.jcc32 4 0xa3).check 0x4068e5 = true := by decide +kernel

/-- `je` (`jcc rel32`) at `0x4068e5` goes to `0x40698e`. -/
theorem jump_68e5 {h st w i u es} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP.toNat = 0x4068e5)
    (step : Engine.step P st (.run i) = .next u es) : Control.selected u ∧ u.RIP.toNat = 0x40698e := by
  have ipB : st.RIP = 0x4068e5 := BitVec.eq_of_toNat_eq ip
  obtain ⟨_, ext, _, dest⟩ := JumpForm.step_exact (.jcc32 4 0xa3) inv.endpoint.refined.machine sel
    (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ipB]; exact chk68e5) step
  have zf := zf_68e5 inv src sel ip
  simp only at dest
  rw [condHolds_4, zf, if_pos rfl, ipB] at dest
  refine ⟨by unfold Control.selected; rw [ext]; exact sel, by rw [dest]; decide⟩

/-! ## The guarded blocks of `compare_bytes` are dead -/

/-- A register-free row with one anchor `J`, whose own step always goes to `T` off the row: PID 1
is never on its live spans. -/
theorem dead_of {R : Row} (closed : R.closed = true) (hand : R.byHand = []) (noBytes : R.bytes = [])
    (dead : R.dead = []) (rets : R.returns = []) {J T : Nat} (anch : R.anchors = [Span.at J])
    (jump : ∀ {h st w i u es}, Invariant installed h st w → SourceFacts h st →
      Control.selected st → st.RIP.toNat = J → Engine.step P st (.run i) = .next u es →
      Control.selected u ∧ u.RIP.toNat = T)
    (reachedT : ReleasePC.reached T = true)
    (offT : (R.live ++ R.anchors).all (fun p => !(decide (p.lo ≤ T) && decide (T ≤ p.hi))) = true)
    {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st) (sel : Control.selected st)
    (on : ∃ p ∈ R.live, onSpan h (ThreadContext.capture st) p) : False := by
  have holds := Row.holds_regs_src R closed (by simp [hand]) noBytes (by simp [dead]) inv src
  obtain ⟨h0, e0, w0, rest, i0, hEq, inv0, dec, sel0, anchd, _, _, stay, _⟩ :=
    holds _ (here_capture sel) on
  obtain ⟨q, qmem, qon⟩ : ∃ q ∈ R.anchors, onSpan h0 (ThreadContext.capture e0.before) q := by
    rcases anchd with ⟨_, q⟩ | ⟨q, qm, _⟩
    · exact q
    · rw [rets] at qm; cases qm
  rw [anch, List.mem_singleton] at qmem
  subst qmem
  have ip0 : e0.before.RIP.toNat = J := anchor_pc rfl qon
  obtain ⟨selU, atT⟩ := jump inv0 (src_prefix src hEq) sel0 ip0 (PhaseSrc.anchor_step inv hEq dec)
  obtain ⟨_, p, pm, pon⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
    (by rw [atT]; exact reachedT)
  exact not_on_of_all offT atT ⟨p, pm, pon⟩

def dead1 : Row where
  anchors := [Span.at 0x40682e]
  live := [⟨0x406830, 0x406858, []⟩]

def dead2 : Row where
  anchors := [Span.at 0x40686e]
  live := [⟨0x406870, 0x406897, []⟩]

def dead3 : Row where
  anchors := [Span.at 0x4068a6]
  live := [⟨0x4068a8, 0x4068db, []⟩]

def dead4 : Row where
  anchors := [Span.at 0x4068e5]
  live := [Span.at 0x4068eb]

set_option maxRecDepth 65536 in
theorem dead1_closed : dead1.closed = true := by kept_closed dead1
set_option maxRecDepth 65536 in
theorem dead2_closed : dead2.closed = true := by kept_closed dead2
set_option maxRecDepth 65536 in
theorem dead3_closed : dead3.closed = true := by kept_closed dead3
set_option maxRecDepth 65536 in
theorem dead4_closed : dead4.closed = true := by kept_closed dead4

theorem never1 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (l : 0x406830 ≤ st.RIP.toNat) (hh : st.RIP.toNat ≤ 0x406858) :
    False :=
  dead_of dead1_closed rfl rfl rfl rfl rfl (je_taken j682e zf_682e) (by decide +kernel)
    (by decide) inv src sel ⟨_, by simp [dead1], onSpan_of l hh⟩

theorem never2 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (l : 0x406870 ≤ st.RIP.toNat) (hh : st.RIP.toNat ≤ 0x406897) :
    False :=
  dead_of dead2_closed rfl rfl rfl rfl rfl (je_taken j686e zf_686e) (by decide +kernel)
    (by decide) inv src sel ⟨_, by simp [dead2], onSpan_of l hh⟩

theorem never3 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (l : 0x4068a8 ≤ st.RIP.toNat) (hh : st.RIP.toNat ≤ 0x4068db) :
    False :=
  dead_of dead3_closed rfl rfl rfl rfl rfl (je_taken j68a6 zf_68a6) (by decide +kernel)
    (by decide) inv src sel ⟨_, by simp [dead3], onSpan_of l hh⟩

theorem never4 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP.toNat = 0x4068eb) : False :=
  dead_of dead4_closed rfl rfl rfl rfl rfl jump_68e5 (by decide +kernel)
    (by decide) inv src sel ⟨_, by simp [dead4], on_at ip⟩

def cbLoads : List Nat := [0x406840, 0x406844, 0x406880, 0x406884, 0x4068c0, 0x4068c5, 0x4068ee]

def cbSrcs : List Nat := [0x406837, 0x406858, 0x406840, 0x406877, 0x406897, 0x406880, 0x4068b2,
  0x4068db, 0x4068c0, 0x4068eb]

set_option maxRecDepth 65536 in
private theorem rows_cb : All.allEntries.all (notInto cbSrcs cbLoads) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_cb : All.allEntries.all (contNotInto cbLoads) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem rows_eb : All.allEntries.all (notInto [0x4068e5] [0x4068eb]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_eb : All.allEntries.all (contNotInto [0x4068eb]) = true := by
  decide +kernel

/-- No residue run ends at a load of `compare_bytes`. -/
theorem compare_dead {h s w i u} (r : RunAfter h s w i u)
    (at_ : u.RIP.toNat ∈ 0x4068eb :: cbLoads) : False := by
  rcases List.mem_cons.mp at_ with eb | rest
  · have atS := r.prev_at rows_eb conts_eb (by decide) eb
    have ip : s.RIP.toNat = 0x4068e5 := by rw [atS]; rfl
    have d := (jump_68e5 r.inv r.src r.on ip r.step).2
    rw [eb] at d
    cases d
  · have m := r.prev_of_into rows_cb conts_cb rest
    simp only [cbSrcs, List.mem_cons, List.mem_nil_iff, or_false] at m
    rcases m with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
    all_goals first
      | exact never1 r.inv r.src r.on (by omega) (by omega)
      | exact never2 r.inv r.src r.on (by omega) (by omega)
      | exact never3 r.inv r.src r.on (by omega) (by omega)
      | exact never4 r.inv r.src r.on pc

/-! ## `bstr_max`'s decoder pointer -/

def bsLoads : List Nat := [0x406360, 0x406364, 0x406386]

def bsSrcs : List Nat := [0x406346, 0x406360, 0x406384]

set_option maxRecDepth 65536 in
private theorem rows_bs : All.allEntries.all (notInto bsSrcs bsLoads) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_bs : All.allEntries.all (contNotInto bsLoads) = true := by
  decide +kernel

private theorem bsSrcs_ok : ∀ pc ∈ bsSrcs,
    ((0x406325 ≤ pc ∧ pc ≤ 0x40635c) ∨ (0x406360 ≤ pc ∧ pc ≤ 0x406398)) ∧
      keepsAt .r14 pc = true := by
  decide +kernel

/-- `r14 = 0x447a50` at the three loads of `bstr_max`. -/
theorem r14_bstr {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ bsLoads) :
    u.regValue .r14 = 0x447a50 := by
  have m := r.prev_of_into rows_bs conts_bs at_
  obtain ⟨span, keeps⟩ := bsSrcs_ok _ m
  rw [keeps_step r.inv r.on r.step keeps]
  rcases span with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact r14_out_at r.inv (parts_of_src r.src) (past_of_src r.src) r.on
      (p := ⟨0x406325, 0x40635c, []⟩) (by decide) (onSpan_of lo hi)
  · exact r14_out_at r.inv (parts_of_src r.src) (past_of_src r.src) r.on
      (p := ⟨0x406360, 0x406398, []⟩) (by decide) (onSpan_of lo hi)

end LoadsCmp

open LoadsCmp

/-! ## The guards -/

private theorem loc_406750 : Control.locate 0x406750 = some
    ⟨⟨Img.Fn.f_406720.fn, Img.place_f_406720⟩, 2, 17, Img.Fn.f_406720.b2 Img.place_f_406720⟩ := by
  kernel_rfl

private theorem loc_406754 : Control.locate 0x406754 = some
    ⟨⟨Img.Fn.f_406720.fn, Img.place_f_406720⟩, 2, 18, Img.Fn.f_406720.b2 Img.place_f_406720⟩ := by
  kernel_rfl

private theorem loc_406759 : Control.locate 0x406759 = some
    ⟨⟨Img.Fn.f_406720.fn, Img.place_f_406720⟩, 2, 19, Img.Fn.f_406720.b2 Img.place_f_406720⟩ := by
  kernel_rfl

private theorem loc_40675d : Control.locate 0x40675d = some
    ⟨⟨Img.Fn.f_406720.fn, Img.place_f_406720⟩, 2, 20, Img.Fn.f_406720.b2 Img.place_f_406720⟩ := by
  kernel_rfl

/-- `mov (%rsi,%r11),%rax`. -/
theorem guard_406750 : ResidueGuard 0x406750 :=
  residue_at (p := 0x406750) rfl loc_406750 fun r rip t frame k => by
    residue_block Img.Fn.f_406720.b2
    obtain ⟨si, _, r11⟩ := memcmp_at r (by rw [rip]; decide)
    exact mcLoad r rip frame k (breg := .rsi) (B := 0x4510c0) (fun _ => rfl) si r11
      (by decide +kernel) (fun _ => by rfl)

/-- `mov 0x8(%rsi,%r11),%rbx`. -/
theorem guard_406754 : ResidueGuard 0x406754 :=
  residue_at (p := 0x406754) rfl loc_406754 fun r rip t frame k => by
    residue_block Img.Fn.f_406720.b2
    obtain ⟨si, _, r11⟩ := memcmp_at r (by rw [rip]; decide)
    exact mcLoad r rip frame k (breg := .rsi) (B := 0x4510c0) (fun _ => rfl) si r11
      (by decide +kernel) (fun _ => by rfl)

/-- `mov (%rdx,%r11),%rdi`. -/
theorem guard_406759 : ResidueGuard 0x406759 :=
  residue_at (p := 0x406759) rfl loc_406759 fun r rip t frame k => by
    residue_block Img.Fn.f_406720.b2
    obtain ⟨_, dx, r11⟩ := memcmp_at r (by rw [rip]; decide)
    exact mcLoad r rip frame k (breg := .rdx) (B := 0x447bb0) (fun _ => rfl) dx r11
      (by decide +kernel) (fun _ => by rfl)

/-- `mov 0x8(%rdx,%r11),%r14`. -/
theorem guard_40675d : ResidueGuard 0x40675d :=
  residue_at (p := 0x40675d) rfl loc_40675d fun r rip t frame k => by
    residue_block Img.Fn.f_406720.b2
    obtain ⟨_, dx, r11⟩ := memcmp_at r (by rw [rip]; decide)
    exact mcLoad r rip frame k (breg := .rdx) (B := 0x447bb0) (fun _ => rfl) dx r11
      (by decide +kernel) (fun _ => by rfl)

theorem loadResidue_f_406720_guard : ∀ pc ∈ loadResidue_406720, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_406720, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact guard_406750
  · exact guard_406754
  · exact guard_406759
  · exact guard_40675d

theorem loadResidue_f_406820_guard : ∀ pc ∈ loadResidue_406820, ResidueGuard pc := by
  intro pc mem
  have m : pc ∈ 0x4068eb :: cbLoads := by
    simp only [loadResidue_406820, List.mem_cons, List.not_mem_nil, or_false] at mem
    simp only [cbLoads, List.mem_cons, List.mem_nil_iff, or_false]
    omega
  intro h s w i u r at_
  exact (compare_dead r (by rw [at_]; exact m)).elim

private theorem loc_406360 : Control.locate 0x406360 = some
    ⟨⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩, 8, 25, Img.Fn.f_406310.b8 Img.place_f_406310⟩ := by
  kernel_rfl

private theorem loc_406364 : Control.locate 0x406364 = some
    ⟨⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩, 8, 26, Img.Fn.f_406310.b8 Img.place_f_406310⟩ := by
  kernel_rfl

private theorem loc_406386 : Control.locate 0x406386 = some
    ⟨⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩, 12, 38, Img.Fn.f_406310.b12 Img.place_f_406310⟩ := by
  kernel_rfl

/-- `mov 0x8(%r14),%rdx`. -/
theorem guard_406360 : ResidueGuard 0x406360 :=
  residue_at (p := 0x406360) rfl loc_406360 fun r rip t frame k => by
    residue_block Img.Fn.f_406310.b8
    have v := r14_bstr r (by rw [rip]; decide)
    exact r.regLoad rip frame k (reg := .r14) (lo := 0x447a50) (hi := 0x447a50)
      (by rw [v]; decide) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

/-- `mov 0x10(%r14),%rdi`. -/
theorem guard_406364 : ResidueGuard 0x406364 :=
  residue_at (p := 0x406364) rfl loc_406364 fun r rip t frame k => by
    residue_block Img.Fn.f_406310.b8
    have v := r14_bstr r (by rw [rip]; decide)
    exact r.regLoad rip frame k (reg := .r14) (lo := 0x447a50) (hi := 0x447a50)
      (by rw [v]; decide) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

/-- `add (%r14),%rdi`. -/
theorem guard_406386 : ResidueGuard 0x406386 :=
  residue_at (p := 0x406386) rfl loc_406386 fun r rip t frame k => by
    residue_block Img.Fn.f_406310.b12
    have v := r14_bstr r (by rw [rip]; decide)
    exact r.regLoad rip frame k (reg := .r14) (lo := 0x447a50) (hi := 0x447a50)
      (by rw [v]; decide) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem loadResidue_f_406310_guard : ∀ pc ∈ loadResidue_406310, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_406310, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact guard_406360
  · exact guard_406364
  · exact guard_406386

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
