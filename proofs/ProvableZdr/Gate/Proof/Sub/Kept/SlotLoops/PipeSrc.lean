import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubCore
import ProvableZdr.Gate.Census.Rows.F4005f0

/-! # `gate_cleanup`'s pipe loop: `movl $-1, (%rax)` at `0x400699` (slot loops)

`gate_cleanup` closes the six pipe ends of `SESSION.pipes` (`int[6]` at `[0x451080, 0x451098)`)
and marks each one `-1`:

```
400648 mov $0x10,%ebx          400683 cmp $0x18,%rbx        4006c0 cmp $0x10,%r14
40064d mov $8,%r14d            400687 je 4006e1             4006c4 jne 4006d1
400653 mov $1,%bpl             400689 lea 0x451080(%rbx),%rax  4006c6 xor %r15d,%r15d
400656 mov $0x451080,%rax      400690 add $4,%rbx           4006c9 cmp $0x18,%rbx
40065d nopl (%rax)             400694 xor %ebp,%ebp         4006cd jne 400689
400660 test $1,%bpl            400696 movslq (%rax),%rdi    4006cf jmp 4006e1
400664 je 400680               400699 movl $-1,(%rax)       4006d1 lea 0x451080(%r14),%rax
400666 mov $1,%bpl             40069f mov %r15,%rax         4006d8 add $4,%r14
400669 test %rax,%rax          4006a2 test %rdi,%rdi        4006dc xor %r15d,%r15d
40066c je 4006c0               4006a5 js 400660             4006df jmp 400696
40066e cmp $0x451088,%rax      4006a7 call 400220 (close)
400674 je 4006c0               4006ac mov %r15,%rax
400676 lea 4(%rax),%r15        4006af jmp 400660
40067a jmp 400696              400680 mov %rax,%r15
```

Six register rows of the kept-since engine carry the facts:
* `rowBR` (`rbx ∈ {0x10, 0x14, 0x18}`, `r14 ∈ {8, 0xc, 0x10}`), over the whole loop and the close
  wrapper it calls; anchors the `mov`s and `add`s of the two counters;
* `rowB689` and `rowR6d1`: at the two `lea`s that are branch targets, the counter is not at its
  end (the `cmp` before the jcc anchor);
* `rowH` (`rax` at the loop head) and `rowF` (`r15`, the next pointer) take values in
  `{0, 0x451080, 0x451084, 0x451088}`, by a joint induction on the history length;
* `rowS` (`rax` at the store): one of the six ints.
`s_word_at_src` uses the current state's source facts for each row and restricts their archive
to the earlier history whenever the proof follows a predecessor.
The store `movl $-1, (%rax)` then writes `[rax, rax + 4) ⊆ [0x451080, 0x451098)`: it misses
`ACTIVE` and the child slot. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census

set_option maxRecDepth 100000

namespace Pipe

/-! ## Steps -/

theorem q648 : OwnStep 0x400648 fun t u => u.regValue .rbx = 0x10 ∧ Keeps [] t u :=
  ownStep_keep F4005f0.row400648 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q64d : OwnStep 0x40064d fun t u => u.regValue .r14 = 8 ∧ Keeps [.rbx] t u :=
  ownStep_keep F4005f0.row40064d rfl _ (by decide +kernel) fun hold => hold.writes
theorem q656 : OwnStep 0x400656 fun t u => u.regValue .rax = 0x451080 ∧ Keeps [] t u :=
  ownStep_keep F4005f0.row400656 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q669 : OwnStep 0x400669 fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
    (t.regValue .rax &&& t.regValue .rax == 0) ∧ Keeps [.rax] t u :=
  ownStep_keep F4005f0.row400669 rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
theorem q66e : OwnStep 0x40066e fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
    (t.regValue .rax - 0x451088 == 0) ∧ Keeps [.rax] t u :=
  ownStep_keep F4005f0.row40066e rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
theorem q676 : OwnStep 0x400676 fun t u => u.regValue .r15 = t.regValue .rax + 4 ∧
    Keeps [.rax] t u :=
  ownStep_keep F4005f0.row400676 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q680 : OwnStep 0x400680 fun t u => u.regValue .r15 = t.regValue .rax ∧ Keeps [] t u :=
  ownStep_keep F4005f0.row400680 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q683 : OwnStep 0x400683 fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
    (t.regValue .rbx - 0x18 == 0) ∧ Keeps [.rbx] t u :=
  ownStep_keep F4005f0.row400683 rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
theorem q689 : OwnStep 0x400689 fun t u => u.regValue .rax = t.regValue .rbx + 0x451080 ∧
    Keeps [.rbx, .r14] t u :=
  ownStep_keep F4005f0.row400689 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q690 : OwnStep 0x400690 fun t u => u.regValue .rbx = t.regValue .rbx + 4 ∧
    Keeps [.rax, .r14] t u :=
  ownStep_keep F4005f0.row400690 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q694 : OwnStep 0x400694 fun t u => True ∧ Keeps [.rax] t u :=
  ownStep_keep F4005f0.row400694 rfl _ (by decide +kernel) fun _ => trivial
theorem q69f : OwnStep 0x40069f fun t u => u.regValue .rax = t.regValue .r15 ∧ Keeps [] t u :=
  ownStep_keep F4005f0.row40069f rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6ac : OwnStep 0x4006ac fun t u => u.regValue .rax = t.regValue .r15 ∧ Keeps [] t u :=
  ownStep_keep F4005f0.row4006ac rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6c0 : OwnStep 0x4006c0 fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
    (t.regValue .r14 - 0x10 == 0) ∧ Keeps [.r14] t u :=
  ownStep_keep F4005f0.row4006c0 rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
theorem q6c6 : OwnStep 0x4006c6 fun t u =>
    (∃ x : BitVec 32, u.regValue .r15 = (x ^^^ x).setWidth 64) ∧ Keeps [] t u :=
  ownStep_keep F4005f0.row4006c6 rfl _ (by decide +kernel) fun hold => ⟨_, hold.writes⟩
theorem q6c9 : OwnStep 0x4006c9 fun t u => (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
    (t.regValue .rbx - 0x18 == 0) ∧ Keeps [.rbx] t u :=
  ownStep_keep F4005f0.row4006c9 rfl _ (by decide +kernel) fun hold => hold.flags.2.2.2.1
theorem q6d1 : OwnStep 0x4006d1 fun t u => u.regValue .rax = t.regValue .r14 + 0x451080 ∧
    Keeps [.rbx, .r14] t u :=
  ownStep_keep F4005f0.row4006d1 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6d8 : OwnStep 0x4006d8 fun t u => u.regValue .r14 = t.regValue .r14 + 4 ∧
    Keeps [.rax, .rbx] t u :=
  ownStep_keep F4005f0.row4006d8 rfl _ (by decide +kernel) fun hold => hold.writes
theorem q6dc : OwnStep 0x4006dc fun t u =>
    (∃ x : BitVec 32, u.regValue .r15 = (x ^^^ x).setWidth 64) ∧ Keeps [.rax] t u :=
  ownStep_keep F4005f0.row4006dc rfl _ (by decide +kernel) fun hold => ⟨_, hold.writes⟩

theorem j66c : JccAt 0x40066c 0x4006c0 0x40066e 4 :=
  jccAt_of (pc := 0x40066c) (target := 0x4006c0) 4 0x52 (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x66c 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
theorem j674 : JccAt 0x400674 0x4006c0 0x400676 4 :=
  jccAt_of (pc := 0x400674) (target := 0x4006c0) 4 0x4a (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x674 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
theorem j687 : JccAt 0x400687 0x4006e1 0x400689 4 :=
  jccAt_of (pc := 0x400687) (target := 0x4006e1) 4 0x58 (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x687 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
theorem j6c4 : JccAt 0x4006c4 0x4006d1 0x4006c6 5 :=
  jccAt_of (pc := 0x4006c4) (target := 0x4006d1) 5 0x0b (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x6c4 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
theorem j6cd : JccAt 0x4006cd 0x400689 0x4006cf 5 :=
  jccAt_of (pc := 0x4006cd) (target := 0x400689) 5 0xba (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x6cd 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

theorem p648 : PrevOK (0x400648, 0x40064d) = true := by decide +kernel
theorem p66c : PrevOK (0x400669, 0x40066c) = true := by decide +kernel
theorem p66e : PrevOK (0x40066c, 0x40066e) = true := by decide +kernel
theorem p674 : PrevOK (0x40066e, 0x400674) = true := by decide +kernel
theorem p676 : PrevOK (0x400674, 0x400676) = true := by decide +kernel
theorem p687 : PrevOK (0x400683, 0x400687) = true := by decide +kernel
theorem p690 : PrevOK (0x400689, 0x400690) = true := by decide +kernel
theorem p694 : PrevOK (0x400690, 0x400694) = true := by decide +kernel
theorem p6c4 : PrevOK (0x4006c0, 0x4006c4) = true := by decide +kernel
theorem p6cd : PrevOK (0x4006c9, 0x4006cd) = true := by decide +kernel
theorem p6d8 : PrevOK (0x4006d1, 0x4006d8) = true := by decide +kernel
theorem p6dc : PrevOK (0x4006d8, 0x4006dc) = true := by decide +kernel

theorem r6e1 : ReleasePC.reached 0x4006e1 = true := by decide +kernel
theorem r6cf : ReleasePC.reached 0x4006cf = true := by decide +kernel
theorem r6c6 : ReleasePC.reached 0x4006c6 = true := by decide +kernel

/-! ## Rows -/

/-- The two counters, over the loop and the close wrapper. -/
def rowBR : Row where
  anchors := [Span.at 0x40064d, Span.at 0x400690, Span.at 0x4006d8]
  live := [⟨0x400653, 0x400689, []⟩, ⟨0x400694, 0x4006d1, []⟩, ⟨0x4006dc, 0x4006df, []⟩,
    ⟨0x400220, 0x400234, [0x4006a7]⟩]
  regs := [.rbx, .r14]
  byHand := [0x400699]

/-- `rbx` at `lea 0x451080(%rbx),%rax`. -/
def rowB689 : Row where
  anchors := [Span.at 0x400687, Span.at 0x4006cd]
  live := [Span.at 0x400689]
  regs := [.rbx]

/-- `r14` at `lea 0x451080(%r14),%rax`. -/
def rowR6d1 : Row where
  anchors := [Span.at 0x4006c4]
  live := [Span.at 0x4006d1]
  regs := [.r14]

/-- `rax` from the loop head to the `lea` of the next pointer. -/
def rowH : Row where
  anchors := [Span.at 0x400656, Span.at 0x40069f, Span.at 0x4006ac]
  live := [⟨0x40065d, 0x40067a, []⟩, Span.at 0x400680, ⟨0x4006a2, 0x4006a5, []⟩, Span.at 0x4006af]
  regs := [.rax]

/-- The next pointer `r15`, up to the loop head. -/
def rowF : Row where
  anchors := [Span.at 0x400676, Span.at 0x400680, Span.at 0x4006c6, Span.at 0x4006dc]
  live := [Span.at 0x40067a, ⟨0x400683, 0x4006a7, []⟩, ⟨0x400220, 0x400234, [0x4006a7]⟩,
    Span.at 0x4006ac, ⟨0x4006c9, 0x4006cd, []⟩, Span.at 0x4006df]
  regs := [.r15]
  byHand := [0x400699]

/-- `rax` at the store. -/
def rowS : Row where
  anchors := [Span.at 0x400676, Span.at 0x400694, Span.at 0x4006dc]
  live := [Span.at 0x40067a, ⟨0x400696, 0x400699, []⟩, Span.at 0x4006df]
  regs := [.rax]
  byHand := [0x400699]

theorem closedBR : rowBR.closed = true := by decide +kernel
theorem closedB689 : rowB689.closed = true := by decide +kernel
theorem closedR6d1 : rowR6d1.closed = true := by decide +kernel
theorem closedH : rowH.closed = true := by decide +kernel
theorem closedF : rowF.closed = true := by decide +kernel
theorem closedS : rowS.closed = true := by decide +kernel

/-! ## Values -/

abbrev SetS (v : BitVec 64) : Prop := v = 0 ∨ v = 0x451080 ∨ v = 0x451084 ∨ v = 0x451088
abbrev SetB (v : BitVec 64) : Prop := v = 0x10 ∨ v = 0x14 ∨ v = 0x18
abbrev SetR (v : BitVec 64) : Prop := v = 8 ∨ v = 0xc ∨ v = 0x10

theorem s_next {v : BitVec 64} (hs : SetS v) (z : (v &&& v == 0) = false)
    (c : (v - 0x451088 == 0) = false) :
    SetS (v + 4) ∧ 0x451080 ≤ v.toNat ∧ v.toNat ≤ 0x451094 := by
  rcases hs with rfl | rfl | rfl | rfl <;> revert z c <;> decide

theorem b_next {v : BitVec 64} (hb : SetB v) (c : (v - 0x18 == 0) = false) :
    SetB (v + 4) ∧ 0x451080 ≤ (v + 0x451080).toNat ∧ (v + 0x451080).toNat ≤ 0x451094 := by
  rcases hb with rfl | rfl | rfl <;> revert c <;> decide

theorem r_next {v : BitVec 64} (hr : SetR v) (c : (v - 0x10 == 0) = false) :
    SetR (v + 4) ∧ 0x451080 ≤ (v + 0x451080).toNat ∧ (v + 0x451080).toNat ≤ 0x451094 := by
  rcases hr with rfl | rfl | rfl <;> revert c <;> decide

/-- A word address of the pipe array: one of the six ints. -/
theorem word_of {x : Nat} (lo : 0x451080 ≤ x) (hi : x ≤ 0x451094) (al : x % 4 = 0) :
    ∃ k < 6, x = 0x451080 + 4 * k :=
  ⟨(x - 0x451080) / 4, by omega, by omega⟩

theorem s_word {v : BitVec 64} (hs : SetS v) (z : (v &&& v == 0) = false)
    (c : (v - 0x451088 == 0) = false) : ∃ k < 6, v.toNat = 0x451080 + 4 * k := by
  have al : v.toNat % 4 = 0 := by rcases hs with rfl | rfl | rfl | rfl <;> revert z c <;> decide
  obtain ⟨_, lo, hi⟩ := s_next hs z c
  exact word_of lo hi al

theorem b_word {v : BitVec 64} (hb : SetB v) (c : (v - 0x18 == 0) = false) :
    ∃ k < 6, (v + 0x451080).toNat = 0x451080 + 4 * k := by
  have al : (v + 0x451080).toNat % 4 = 0 := by
    rcases hb with rfl | rfl | rfl <;> revert c <;> decide
  obtain ⟨_, lo, hi⟩ := b_next hb c
  exact word_of lo hi al

theorem r_word {v : BitVec 64} (hr : SetR v) (c : (v - 0x10 == 0) = false) :
    ∃ k < 6, (v + 0x451080).toNat = 0x451080 + 4 * k := by
  have al : (v + 0x451080).toNat % 4 = 0 := by
    rcases hr with rfl | rfl | rfl <;> revert c <;> decide
  obtain ⟨_, lo, hi⟩ := r_next hr c
  exact word_of lo hi al

theorem xor_self (x : BitVec 32) : (x ^^^ x).setWidth 64 = 0 := by simp

/-! ## Helpers -/

/-- A jcc anchor of a row does not step to `off`, an exit off the row. -/
theorem not_exit {r : Row} {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ r.live, onSpan h (Machine.ThreadContext.capture s) p) {h0 rest : List Edge}
    {e0 : Edge} (hEq : h = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    (selU : Control.selected e0.after) {off : Nat} (reach : ReleasePC.reached off = true)
    (offRow : ∀ p ∈ r.live ++ r.anchors, off < p.lo ∨ p.hi < off)
    (d : e0.after.RIP.toNat = off) : False := by
  obtain ⟨_, onU⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
      (by rw [d]; exact reach)
  exact off_spans d offRow onU

theorem rg {s u : KernelState} {rs : List X86.Syntax.Reg}
    (regs : ∀ reg ∈ rs, (Machine.ThreadContext.capture s).get reg = u.regValue reg)
    (r : X86.Syntax.Reg) (m : r ∈ rs) : s.regValue r = u.regValue r :=
  regs r m

theorem shorter {h h0 pre1 post1 rest : List Edge} {e0 e1 : Edge} {n : Nat}
    (len : h.length ≤ n + 1) (hEq : h = h0 ++ e0 :: rest) (hEq1 : h0 = pre1 ++ e1 :: post1) :
    pre1.length ≤ n := by
  subst hEq hEq1
  simp at len
  omega

/-! ## `rbx ≠ 0x18` and `r14 ≠ 0x10` at the two `lea`s -/

theorem b689_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    (ip : s.RIP.toNat = 0x400689) : (s.regValue .rbx - 0x18 == 0) = false := by
  have on : ∃ p ∈ rowB689.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨_, by simp [rowB689], on_at ip⟩
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
    holds_of_src closedB689 rfl rfl inv src _ (here_capture sel) on
  have src0 := src_prefix src hEq
  have st := (after_edge (hEq ▸ inv.reached)).1
  rw [dec] at st
  rw [rg regs .rbx (by simp [rowB689])]
  rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
  · simp only [rowB689, List.mem_cons, List.mem_nil_iff, or_false] at pm
    rcases pm with rfl | rfl
    · obtain ⟨ipN, _⟩ := rip_of_on pon
      replace ipN : e0.before.RIP.toNat = _ := ipN
      obtain ⟨selU, keep, dir, _, fall⟩ := j687.step inv0 sel0 ipN st
      have fz : e0.after.RIP.toNat = 0x400689 := by
        rcases dir with d | d
        · exact (not_exit inv sel on hEq stay selU r6e1 (by decide) d).elim
        · exact d
      have z := fall fz
      obtain ⟨_, e1, _, _, _, _, _, _, ⟨z1, k1⟩, cap1⟩ :=
        prev_step_src inv0 src0 sel0 ipN p687 q683
      rw [condHolds_4, flags_of_cap cap1, z1] at z
      rw [keep .rbx, reg_of_cap cap1 .rbx, k1 .rbx (by simp)]
      exact z
    · obtain ⟨ipN, _⟩ := rip_of_on pon
      replace ipN : e0.before.RIP.toNat = _ := ipN
      obtain ⟨selU, keep, dir, taken, _⟩ := j6cd.step inv0 sel0 ipN st
      have tk : e0.after.RIP.toNat = 0x400689 := by
        rcases dir with d | d
        · exact d
        · exact (not_exit inv sel on hEq stay selU r6cf (by decide) d).elim
      have z := taken tk
      obtain ⟨_, e1, _, _, _, _, _, _, ⟨z1, k1⟩, cap1⟩ :=
        prev_step_src inv0 src0 sel0 ipN p6cd q6c9
      rw [condHolds_5, flags_of_cap cap1, z1, Bool.not_eq_true'] at z
      rw [keep .rbx, reg_of_cap cap1 .rbx, k1 .rbx (by simp)]
      exact z
  · simp [rowB689] at pm

theorem r6d1_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    (ip : s.RIP.toNat = 0x4006d1) : (s.regValue .r14 - 0x10 == 0) = false := by
  have on : ∃ p ∈ rowR6d1.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨_, by simp [rowR6d1], on_at ip⟩
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
    holds_of_src closedR6d1 rfl rfl inv src _ (here_capture sel) on
  have src0 := src_prefix src hEq
  have st := (after_edge (hEq ▸ inv.reached)).1
  rw [dec] at st
  rw [rg regs .r14 (by simp [rowR6d1])]
  rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
  · simp only [rowR6d1, List.mem_cons, List.mem_nil_iff, or_false] at pm
    subst pm
    obtain ⟨ipN, _⟩ := rip_of_on pon
    replace ipN : e0.before.RIP.toNat = _ := ipN
    obtain ⟨selU, keep, dir, taken, _⟩ := j6c4.step inv0 sel0 ipN st
    have tk : e0.after.RIP.toNat = 0x4006d1 := by
      rcases dir with d | d
      · exact d
      · exact (not_exit inv sel on hEq stay selU r6c6 (by decide) d).elim
    have z := taken tk
    obtain ⟨_, e1, _, _, _, _, _, _, ⟨z1, k1⟩, cap1⟩ :=
      prev_step_src inv0 src0 sel0 ipN p6c4 q6c0
    rw [condHolds_5, flags_of_cap cap1, z1, Bool.not_eq_true'] at z
    rw [keep .r14, reg_of_cap cap1 .r14, k1 .r14 (by simp)]
    exact z
  · simp [rowR6d1] at pm

/-! ## The counters -/

theorem br_ind_src : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    Control.selected s →
    (∃ p ∈ rowBR.live, onSpan h (Machine.ThreadContext.capture s) p) →
    SetB (s.regValue .rbx) ∧ SetR (s.regValue .r14) := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv src sel on
    obtain ⟨h0, e0, _, rest, _, hEq, _⟩ :=
      holds_of_src closedBR rfl rfl inv src _ (here_capture sel) on
    rw [hEq] at len
    simp at len
  | succ n ih =>
    intro h s w len inv src sel on
    obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
      holds_of_src closedBR rfl rfl inv src _ (here_capture sel) on
    have src0 := src_prefix src hEq
    have st := (after_edge (hEq ▸ inv.reached)).1
    rw [dec] at st
    rw [rg regs .rbx (by simp [rowBR]),
      rg regs .r14 (by simp [rowBR])]
    rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [rowBR, List.mem_cons, List.mem_nil_iff, or_false] at pm
      rcases pm with rfl | rfl | rfl
      · -- `mov $8,%r14d`, after `mov $0x10,%ebx`
        obtain ⟨ipN, _⟩ := rip_of_on pon
        replace ipN : e0.before.RIP.toNat = _ := ipN
        obtain ⟨_, w14, k14⟩ := q64d.step inv0 sel0 ipN st
        obtain ⟨_, e1, _, _, _, _, _, _, ⟨wb, _⟩, cap1⟩ :=
          prev_step_src inv0 src0 sel0 ipN p648 q648
        rw [w14, k14 .rbx (by simp), reg_of_cap cap1 .rbx, wb]
        decide
      · -- `add $4,%rbx`
        obtain ⟨ipN, _⟩ := rip_of_on pon
        replace ipN : e0.before.RIP.toNat = _ := ipN
        obtain ⟨_, wb, kb⟩ := q690.step inv0 sel0 ipN st
        obtain ⟨pre1, e1, post1, _, hEq1, sel1, ip1, inv1, ⟨_, k1⟩, cap1⟩ :=
          prev_step_src inv0 src0 sel0 ipN p690 q689
        have src1 := src_prefix src0 hEq1
        have ih1 := ih (shorter len hEq hEq1) inv1 src1 sel1
          ⟨⟨0x400653, 0x400689, []⟩, by simp [rowBR], on_in (by omega) (by omega)⟩
        have ne := b689_src inv1 src1 sel1 ip1
        rw [wb, kb .r14 (by simp), reg_of_cap cap1 .rbx, reg_of_cap cap1 .r14, k1 .rbx (by simp),
          k1 .r14 (by simp)]
        exact ⟨(b_next ih1.1 ne).1, ih1.2⟩
      · -- `add $4,%r14`
        obtain ⟨ipN, _⟩ := rip_of_on pon
        replace ipN : e0.before.RIP.toNat = _ := ipN
        obtain ⟨_, wr, kr⟩ := q6d8.step inv0 sel0 ipN st
        obtain ⟨pre1, e1, post1, _, hEq1, sel1, ip1, inv1, ⟨_, k1⟩, cap1⟩ :=
          prev_step_src inv0 src0 sel0 ipN p6d8 q6d1
        have src1 := src_prefix src0 hEq1
        have ih1 := ih (shorter len hEq hEq1) inv1 src1 sel1
          ⟨⟨0x400694, 0x4006d1, []⟩, by simp [rowBR], on_in (by omega) (by omega)⟩
        have ne := r6d1_src inv1 src1 sel1 ip1
        rw [wr, kr .rbx (by simp), reg_of_cap cap1 .rbx, reg_of_cap cap1 .r14, k1 .rbx (by simp),
          k1 .r14 (by simp)]
        exact ⟨ih1.1, (r_next ih1.2 ne).1⟩
    · simp [rowBR] at pm

theorem br_at_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    (on : ∃ p ∈ rowBR.live, onSpan h (Machine.ThreadContext.capture s) p) :
    SetB (s.regValue .rbx) ∧ SetR (s.regValue .r14) :=
  br_ind_src _ (Nat.le_refl _) inv src sel on

/-! ## The pointers -/

/-- At `lea 4(%rax),%r15`: `rax` is neither null nor the end of the first pair. -/
theorem at676_src {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    (sel : Control.selected t)
    (ip : t.RIP.toNat = 0x400676) :
    (t.regValue .rax &&& t.regValue .rax == 0) = false ∧
      (t.regValue .rax - 0x451088 == 0) = false := by
  obtain ⟨_, e1, _, _, hEq1, sel1, ip1, inv1, ⟨k1, _, _, fall1⟩, cap1⟩ :=
      prev_step_src inv src sel ip p676 j674
  have src1 := src_prefix src hEq1
  have f1 := fall1 (by rw [← rip_of_cap cap1]; exact ip)
  obtain ⟨_, e2, _, _, hEq2, sel2, ip2, inv2, ⟨z2, k2⟩, cap2⟩ :=
    prev_step_src inv1 src1 sel1 ip1 p674 q66e
  have src2 := src_prefix src1 hEq2
  obtain ⟨_, e3, _, _, hEq3, sel3, ip3, inv3, ⟨k3, _, _, fall3⟩, cap3⟩ :=
    prev_step_src inv2 src2 sel2 ip2 p66e j66c
  have src3 := src_prefix src2 hEq3
  have f3 := fall3 (by rw [← rip_of_cap cap3]; exact ip2)
  obtain ⟨_, e4, _, _, _, _, _, _, ⟨z4, k4⟩, cap4⟩ :=
    prev_step_src inv3 src3 sel3 ip3 p66c q669
  rw [condHolds_4, flags_of_cap cap2, z2] at f1
  rw [condHolds_4, flags_of_cap cap4, z4] at f3
  have a1 : t.regValue .rax = e2.before.regValue .rax := by
    rw [reg_of_cap cap1 .rax, k1 .rax, reg_of_cap cap2 .rax, k2 .rax (by simp)]
  have a2 : e2.before.regValue .rax = e4.before.regValue .rax := by
    rw [reg_of_cap cap3 .rax, k3 .rax, reg_of_cap cap4 .rax, k4 .rax (by simp)]
  rw [a1]
  refine ⟨?_, f1⟩
  rw [a2]
  exact f3

theorem hf_ind_src : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    Control.selected s →
    ((∃ p ∈ rowH.live, onSpan h (Machine.ThreadContext.capture s) p) → SetS (s.regValue .rax)) ∧
    ((∃ p ∈ rowF.live, onSpan h (Machine.ThreadContext.capture s) p) → SetS (s.regValue .r15)) := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv src sel
    constructor
    · intro on
      obtain ⟨h0, e0, _, rest, _, hEq, _⟩ :=
        holds_of_src closedH rfl rfl inv src _ (here_capture sel) on
      rw [hEq] at len
      simp at len
    · intro on
      obtain ⟨h0, e0, _, rest, _, hEq, _⟩ :=
        holds_of_src closedF rfl rfl inv src _ (here_capture sel) on
      rw [hEq] at len
      simp at len
  | succ n ih =>
    intro h s w len inv src sel
    constructor
    · intro on
      obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
        holds_of_src closedH rfl rfl inv src _ (here_capture sel) on
      have src0 := src_prefix src hEq
      have st := (after_edge (hEq ▸ inv.reached)).1
      rw [dec] at st
      have len0 : h0.length ≤ n := by rw [hEq] at len; simp at len; omega
      rw [rg regs .rax (by simp [rowH])]
      rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
      · simp only [rowH, List.mem_cons, List.mem_nil_iff, or_false] at pm
        rcases pm with rfl | rfl | rfl
        · obtain ⟨ipN, _⟩ := rip_of_on pon
          replace ipN : e0.before.RIP.toNat = _ := ipN
          obtain ⟨_, wa, _⟩ := q656.step inv0 sel0 ipN st
          rw [wa]
          decide
        · obtain ⟨ipN, _⟩ := rip_of_on pon
          replace ipN : e0.before.RIP.toNat = _ := ipN
          obtain ⟨_, wa, _⟩ := q69f.step inv0 sel0 ipN st
          rw [wa]
          exact (ih len0 inv0 src0 sel0).2
              ⟨⟨0x400683, 0x4006a7, []⟩, by simp [rowF], on_in (by omega) (by omega)⟩
        · obtain ⟨ipN, _⟩ := rip_of_on pon
          replace ipN : e0.before.RIP.toNat = _ := ipN
          obtain ⟨_, wa, _⟩ := q6ac.step inv0 sel0 ipN st
          rw [wa]
          exact (ih len0 inv0 src0 sel0).2 ⟨_, by simp [rowF], on_at ipN⟩
      · simp [rowH] at pm
    · intro on
      obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
        holds_of_src closedF rfl rfl inv src _ (here_capture sel) on
      have src0 := src_prefix src hEq
      have st := (after_edge (hEq ▸ inv.reached)).1
      rw [dec] at st
      have len0 : h0.length ≤ n := by rw [hEq] at len; simp at len; omega
      rw [rg regs .r15 (by simp [rowF])]
      rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
      · simp only [rowF, List.mem_cons, List.mem_nil_iff, or_false] at pm
        rcases pm with rfl | rfl | rfl | rfl
        · obtain ⟨ipN, _⟩ := rip_of_on pon
          replace ipN : e0.before.RIP.toNat = _ := ipN
          obtain ⟨_, wf, _⟩ := q676.step inv0 sel0 ipN st
          have hs := (ih len0 inv0 src0 sel0).1
              ⟨⟨0x40065d, 0x40067a, []⟩, by simp [rowH], on_in (by omega) (by omega)⟩
          obtain ⟨z, c⟩ := at676_src inv0 src0 sel0 ipN
          rw [wf]
          exact (s_next hs z c).1
        · obtain ⟨ipN, _⟩ := rip_of_on pon
          replace ipN : e0.before.RIP.toNat = _ := ipN
          obtain ⟨_, wf, _⟩ := q680.step inv0 sel0 ipN st
          rw [wf]
          exact (ih len0 inv0 src0 sel0).1 ⟨_, by simp [rowH], on_at ipN⟩
        · obtain ⟨ipN, _⟩ := rip_of_on pon
          replace ipN : e0.before.RIP.toNat = _ := ipN
          obtain ⟨_, ⟨x, wf⟩, _⟩ := q6c6.step inv0 sel0 ipN st
          rw [wf, xor_self]
          decide
        · obtain ⟨ipN, _⟩ := rip_of_on pon
          replace ipN : e0.before.RIP.toNat = _ := ipN
          obtain ⟨_, ⟨x, wf⟩, _⟩ := q6dc.step inv0 sel0 ipN st
          rw [wf, xor_self]
          decide
      · simp [rowF] at pm

theorem h_at_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    (on : ∃ p ∈ rowH.live, onSpan h (Machine.ThreadContext.capture s) p) : SetS (s.regValue .rax) :=
  (hf_ind_src _ (Nat.le_refl _) inv src sel).1 on

/-! ## The store -/

/-- At the load `movslq (%rax),%rdi` (`0x400696`) and the store (`0x400699`) `rax` is one of
the six ints. -/
theorem s_word_at_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    (ip : s.RIP.toNat = 0x400696 ∨ s.RIP.toNat = 0x400699) :
    ∃ k < 6, (s.regValue .rax).toNat = 0x451080 + 4 * k := by
  have on : ∃ p ∈ rowS.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨⟨0x400696, 0x400699, []⟩, by simp [rowS], on_in (by omega) (by omega)⟩
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
    holds_of_src closedS rfl rfl inv src _ (here_capture sel) on
  have src0 := src_prefix src hEq
  have st := (after_edge (hEq ▸ inv.reached)).1
  rw [dec] at st
  rw [rg regs .rax (by simp [rowS])]
  rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
  · simp only [rowS, List.mem_cons, List.mem_nil_iff, or_false] at pm
    rcases pm with rfl | rfl | rfl
    · -- `lea 4(%rax),%r15`
      obtain ⟨ipN, _⟩ := rip_of_on pon
      replace ipN : e0.before.RIP.toNat = _ := ipN
      obtain ⟨_, _, ka⟩ := q676.step inv0 sel0 ipN st
      have hs := h_at_src inv0 src0 sel0
          ⟨⟨0x40065d, 0x40067a, []⟩, by simp [rowH], on_in (by omega) (by omega)⟩
      obtain ⟨z, c⟩ := at676_src inv0 src0 sel0 ipN
      rw [ka .rax (by simp)]
      exact s_word hs z c
    · -- `xor %ebp,%ebp`, after `lea 0x451080(%rbx),%rax; add $4,%rbx`
      obtain ⟨ipN, _⟩ := rip_of_on pon
      replace ipN : e0.before.RIP.toNat = _ := ipN
      obtain ⟨_, _, ka⟩ := q694.step inv0 sel0 ipN st
      obtain ⟨_, e1, _, _, hEq1, sel1, ip1, inv1, ⟨_, k1⟩, cap1⟩ :=
        prev_step_src inv0 src0 sel0 ipN p694 q690
      have src1 := src_prefix src0 hEq1
      obtain ⟨_, e2, _, _, hEq2, sel2, ip2, inv2, ⟨w2, _⟩, cap2⟩ :=
        prev_step_src inv1 src1 sel1 ip1 p690 q689
      have src2 := src_prefix src1 hEq2
      have hb := (br_at_src inv2 src2 sel2
          ⟨⟨0x400653, 0x400689, []⟩, by simp [rowBR], on_in (by omega) (by omega)⟩).1
      have ne := b689_src inv2 src2 sel2 ip2
      rw [ka .rax (by simp), reg_of_cap cap1 .rax, k1 .rax (by simp), reg_of_cap cap2 .rax, w2]
      exact b_word hb ne
    · -- `xor %r15d,%r15d`, after `lea 0x451080(%r14),%rax; add $4,%r14`
      obtain ⟨ipN, _⟩ := rip_of_on pon
      replace ipN : e0.before.RIP.toNat = _ := ipN
      obtain ⟨_, _, ka⟩ := q6dc.step inv0 sel0 ipN st
      obtain ⟨_, e1, _, _, hEq1, sel1, ip1, inv1, ⟨_, k1⟩, cap1⟩ :=
        prev_step_src inv0 src0 sel0 ipN p6dc q6d8
      have src1 := src_prefix src0 hEq1
      obtain ⟨_, e2, _, _, hEq2, sel2, ip2, inv2, ⟨w2, _⟩, cap2⟩ :=
        prev_step_src inv1 src1 sel1 ip1 p6d8 q6d1
      have src2 := src_prefix src1 hEq2
      have hr := (br_at_src inv2 src2 sel2
          ⟨⟨0x400694, 0x4006d1, []⟩, by simp [rowBR], on_in (by omega) (by omega)⟩).2
      have ne := r6d1_src inv2 src2 sel2 ip2
      rw [ka .rax (by simp), reg_of_cap cap1 .rax, k1 .rax (by simp), reg_of_cap cap2 .rax, w2]
      exact r_word hr ne
  · simp [rowS] at pm

end Pipe
/-- `movl $-1, (%rax)` at `0x400699` keeps `ACTIVE` and the child slot. -/
theorem pipe_keepS {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP.toNat = 0x400699) (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨k, lt, eq⟩ := Pipe.s_word_at_src inv sf sel (.inr ip)
  have g : (WriteCensus.gpr64 s 0).toNat = (s.regValue .rax).toNat := rfl
  have z : (0x0 : BitVec 64).toNat = 0 := rfl
  refine keep_of_regDisp WriteCensus.W4005f0.write400699 inv sel (BitVec.eq_of_toNat_eq ip) step
    ?_ ?_
  · rw [g, z]; omega
  · intro j hj
    rw [g, z]
    unfold Sub.MTruncate.ChildSlotAddress
    omega

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
