import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalkCore
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P00
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # The decrypt-failure wipe of `gate_phase`

When the in-place AES-GCM open at `0x401256` fails, `gate_phase` zeroes the `r15` bytes of the
buffer `0x4510c8` it decrypted: `r12 & 7` bytes one by one (`0x401270`), then strides of 8 up to
`r14 = 0x4510c8 + r15` (`0x401280 .. 0x40129b`). Before the call `r15 = rcx - 8` passed
`16 ≤ r15 < 0x100009` (`0x401212`, `0x40121f`), `r12 = rcx = r15 + 8`, and
`r14 = rbx + 0x3088 = 0x4510c8` (`rbx` from `Session.Src.rbxAnchors`). So every store lies in
`[0x4510c8, 0x5510d1)` (`decrypt_withinS`).

Two walks (`PhaseLoopsWalk`), as the exit wipe (`PhaseWipe.lean`):
* `preTable` (`0x401212 .. 0x401256`): the checks and the buffer registers at the call;
* `postTable` (`0x40125d .. 0x4012a6`): the wipe. Its source `0x40125b` is the call's
  continuation; `r12`, `r14`, `r15` there are those at the call (`callRow`, a kept-since row
  anchored at `mov %r15,%r9` `0x401253`, and the first walk at the anchor's end). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus Census.Prov
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Pid1Entries (Taken intoOk)
open Pid1Entries.Tail (Ctx ctxOf rv rv_keep toNat_and_seven eq_zero_iff sub_eq_zero_iff taken2
  taken4 taken5)
open PhaseSrc (here_of anchor_step pc_of_at)

namespace Decrypt

/-! ### Facts -/

inductive DS
  | sub | lt | ok | ok12 | call | aset | tail0 | tail | tailInc | words | word | wordAdded
  deriving DecidableEq

/-- `f = r15`, `c = r12` (`rcx` before `0x40122c`), `r = r14`, `a = rax`. -/
def DG : DS → Vals → Prop
  | .sub, v => v .r15 = (v .rcx + 0xfffffffffffffff8) % 0x10000000000000000
  | .lt, v => v .r15 < 0x100009 ∧ v .rcx = v .r15 + 8
  | .ok, v => 16 ≤ v .r15 ∧ v .r15 < 0x100009 ∧ v .rcx = v .r15 + 8
  | .ok12, v => 16 ≤ v .r15 ∧ v .r15 < 0x100009 ∧ v .r12 = v .r15 + 8
  | .call, v => 16 ≤ v .r15 ∧ v .r15 < 0x100009 ∧ v .r12 = v .r15 + 8 ∧ v .r14 = 0x4510c8
  | .aset, v => 16 ≤ v .r15 ∧ v .r15 < 0x100009 ∧ v .r12 = v .r15 + 8 ∧ v .r14 = 0x4510c8 ∧
      v .rax = 0x4510c8
  | .tail0, v => 16 ≤ v .r15 ∧ v .r15 < 0x100009 ∧ v .r14 = 0x4510c8 ∧ v .r12 = v .r15 % 8 ∧
      1 ≤ v .r12
  | .tail, v => 16 ≤ v .r15 ∧ v .r15 < 0x100009 ∧ v .r14 = 0x4510c8 ∧ 1 ≤ v .r12 ∧
      v .rax + v .r12 = 0x4510c8 + v .r15 % 8 ∧ 0x4510c8 ≤ v .rax
  | .tailInc, v => 16 ≤ v .r15 ∧ v .r15 < 0x100009 ∧ v .r14 = 0x4510c8 ∧ 1 ≤ v .r12 ∧
      v .rax + v .r12 = 0x4510c8 + v .r15 % 8 + 1 ∧ 0x4510c8 < v .rax
  | .words, v => 16 ≤ v .r15 ∧ v .r15 < 0x100009 ∧ v .r14 = 0x4510c8 ∧
      v .rax = 0x4510c8 + v .r15 % 8
  | .word, v => v .r14 ≤ 0x5510d1 ∧ v .rax + 8 ≤ v .r14 ∧ (v .r14 - v .rax) % 8 = 0 ∧
      0x4510c8 ≤ v .rax
  | .wordAdded, v => v .r14 ≤ 0x5510d1 ∧ v .rax ≤ v .r14 ∧ (v .r14 - v .rax) % 8 = 0 ∧
      0x4510c8 ≤ v .rax

theorem DG_congr (sh : DS) (v v' : Vals)
    (e : ∀ r ∈ [X86.Syntax.Reg.rax, .rcx, .r12, .r14, .r15], v' r = v r) (g : DG sh v) :
    DG sh v' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨ea, ec, e12, e14, e15⟩ := e
  cases sh <;> simp only [DG, ea, ec, e12, e14, e15] at g ⊢ <;> exact g

theorem keepMove (sh : DS) (d : X86.Syntax.Reg)
    (out : d ∉ [X86.Syntax.Reg.rax, .rcx, .r12, .r14, .r15] := by decide) :
    ∀ v v' : Vals, (∀ r, r ≠ d → v' r = v r) → DG sh v → DG sh v' :=
  fun v v' e g => DG_congr sh v v' (fun r mem => e r (by rintro rfl; exact out mem)) g

/-! ### Tables -/

def preTable : Table DS := [
  (0x401212, .reg .sub), (0x401219, .jcc 3 none (some .lt)), (0x40121f, .reg .lt),
  (0x401223, .jcc 2 none (some .ok)), (0x401229, .reg .ok), (0x40122c, .reg .ok),
  (0x40122f, .reg .ok12), (0x401236, .reg .call), (0x40123d, .reg .call),
  (0x401245, .reg .call), (0x40124a, .reg .call), (0x40124d, .reg .call),
  (0x401250, .reg .call), (0x401253, .reg .call), (0x401256, .reg .call)]

def preSrc : List Nat :=
  [0x40120e, 0x401212, 0x401219, 0x40121f, 0x401223, 0x401229, 0x40122c, 0x40122f, 0x401236,
   0x40123d, 0x401245, 0x40124a, 0x40124d, 0x401250, 0x401253]

def postTable : Table DS := [
  (0x40125d, .jcc 4 none (some .call)), (0x401263, .reg .call), (0x401266, .reg .aset),
  (0x40126a, .jcc 4 (some .words) (some .tail0)), (0x40126c, .reg .tail0),
  (0x40126f, .reg .tail), (0x401270, .reg .tail), (0x401273, .reg .tail),
  (0x401276, .reg .tailInc), (0x401279, .jcc 5 (some .tail) (some .words)),
  (0x40127b, .reg .words), (0x40127e, .reg .word), (0x401280, .reg .word),
  (0x401283, .reg .word), (0x401287, .reg .word), (0x40128b, .reg .word),
  (0x40128f, .reg .word), (0x401293, .reg .word), (0x401297, .reg .word),
  (0x40129b, .reg .word), (0x40129f, .reg .word), (0x4012a3, .reg .wordAdded),
  (0x4012a6, .jcc 5 (some .word) none)]

def postSrc : List Nat :=
  [0x40125b, 0x40125d, 0x401263, 0x401266, 0x40126a, 0x40126c, 0x40126f, 0x401270, 0x401273,
   0x401276, 0x401279, 0x40127b, 0x40127e, 0x401280, 0x401283, 0x401287, 0x40128b, 0x40128f,
   0x401293, 0x401297, 0x40129b, 0x40129f, 0x4012a3, 0x4012a6]

/-! ### Small facts -/

theorem rv_of {ctx ctx' : Ctx} {r r0 : X86.Syntax.Reg} (val : ctx'.get r = ctx.get r0) :
    rv ctx' r = rv ctx r0 := by
  unfold rv; rw [val]

theorem rv_addc {ctx ctx' : Ctx} {r r0 : X86.Syntax.Reg} {y : BitVec 64} {k : Nat}
    (val : ctx'.get r = ctx.get r0 + y) (hy : y.toNat = k) :
    rv ctx' r = (rv ctx r0 + k) % 0x10000000000000000 := by
  unfold rv; rw [val, BitVec.toNat_add, hy]

theorem rv_addr {ctx ctx' : Ctx} {r r0 r1 : X86.Syntax.Reg}
    (val : ctx'.get r = ctx.get r0 + ctx.get r1) :
    rv ctx' r = (rv ctx r0 + rv ctx r1) % 0x10000000000000000 := by
  unfold rv; rw [val, BitVec.toNat_add]

theorem rv_subOne {ctx ctx' : Ctx} {r r0 : X86.Syntax.Reg} (val : ctx'.get r = ctx.get r0 - 1)
    (pos : 1 ≤ rv ctx r0) : rv ctx' r = rv ctx r0 - 1 :=
  Pid1Entries.Tail.rv_sub_one val pos

theorem rbx_at_40122fS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Control.selected s)
    (pc : s.RIP.toNat = 0x40122f) : rv (ctxOf s) .rbx = 0x44e040 := by
  have rb := Session.Src.rbxAnchors inv src active (.inl (BitVec.eq_of_toNat_eq pc))
  show (s.regValue .rbx).toNat = _
  rw [rb]; rfl

theorem taken3 (ctx : Ctx) : Taken 3 ctx ↔ (StatusFlags.ofRFLAGS ctx.RFLAGS).CF = false := by
  change (!(StatusFlags.ofRFLAGS ctx.RFLAGS).CF) = true ↔ _
  simp

/-! ### The checks before the call -/

theorem s_20e : StepOk DG preTable 0x40120e := by
  intro h s w i u es inv _ active step pc _
  have eff := gEff F4011a0P00.row40120e inv active step pc
  have v := rv_addc (ctx := ctxOf s) (ctx' := ctxOf u) (r := .r15) (r0 := .rcx)
    (y := (0xf8 : BitVec 8).signExtend 64) eff.writes (k := 0xfffffffffffffff8) (by decide +kernel)
  refine land (next := 0x401212) (.reg .sub) eff.rip (by decide)
    ?_
  show rv (ctxOf u) .r15 = (rv (ctxOf u) .rcx + 0xfffffffffffffff8) % 0x10000000000000000
  rw [v, rv_keep (kept_of_effect eff rfl : Kept .r15 s u) .rcx (by decide)]

theorem s_212 : StepOk DG preTable 0x401212 := by
  intro h s w i u es inv _ active step pc c
  have eff := gEff F4011a0P00.row401212 inv active step pc
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
      decide (((ctxOf s).get .r15).toNat < ((0x100009 : BitVec 32).signExtend 64).toNat) :=
    eff.flags.1
  have fact : DG .sub (vals (ctxOf s)) := sourceReg (tbl := preTable) (by decide) c
  simp only [DG, vals] at fact
  refine land (next := 0x401219) (.jcc 3 none (some .lt)) eff.rip (by decide)
    ⟨fun _ => trivial, fun nt => ?_⟩
  have c1 : (StatusFlags.ofRFLAGS u.RFLAGS).CF = true := by
    cases e : (StatusFlags.ofRFLAGS u.RFLAGS).CF with
    | true => rfl
    | false => exact absurd ((taken3 _).mpr e) nt
  rw [cf, decide_eq_true_eq] at c1
  have imm : ((0x100009 : BitVec 32).signExtend 64).toNat = 0x100009 := by decide +kernel
  rw [imm] at c1
  show rv (ctxOf u) .r15 < 0x100009 ∧ rv (ctxOf u) .rcx = rv (ctxOf u) .r15 + 8
  rw [rv_keep k .r15 (by decide), rv_keep k .rcx (by decide)]
  have lt : rv (ctxOf s) .r15 < 0x100009 := c1
  refine ⟨lt, ?_⟩
  have rlt : rv (ctxOf s) .rcx < 0x10000000000000000 := (ctxOf s).get .rcx |>.isLt
  omega

theorem s_21f : StepOk DG preTable 0x40121f := by
  intro h s w i u es inv _ active step pc c
  have eff := gEff F4011a0P00.row40121f inv active step pc
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
      decide (((ctxOf s).get .r15).toNat < ((0x10 : BitVec 8).signExtend 64).toNat) :=
    eff.flags.1
  have fact : DG .lt (vals (ctxOf s)) := sourceReg (tbl := preTable) (by decide) c
  simp only [DG, vals] at fact
  refine land (next := 0x401223) (.jcc 2 none (some .ok)) eff.rip (by decide)
    ⟨fun _ => trivial, fun nt => ?_⟩
  have c0 : (StatusFlags.ofRFLAGS u.RFLAGS).CF = false := by
    cases e : (StatusFlags.ofRFLAGS u.RFLAGS).CF with
    | false => rfl
    | true => exact absurd ((taken2 _).mpr e) nt
  rw [cf, decide_eq_false_iff_not] at c0
  have imm : ((0x10 : BitVec 8).signExtend 64).toNat = 0x10 := by decide +kernel
  rw [imm] at c0
  show 16 ≤ rv (ctxOf u) .r15 ∧ rv (ctxOf u) .r15 < 0x100009 ∧
    rv (ctxOf u) .rcx = rv (ctxOf u) .r15 + 8
  rw [rv_keep k .r15 (by decide), rv_keep k .rcx (by decide)]
  have lo : 16 ≤ rv (ctxOf s) .r15 := Nat.le_of_not_lt c0
  exact ⟨lo, fact.1, fact.2⟩

theorem s_22c : StepOk DG preTable 0x40122c :=
  regStep preTable 0x40122c 0x40122f .ok .ok12 .r12 (fun v => v .rcx)
    (fun inv active step pc => by
      have eff := gEff F4011a0P00.row40122c inv active step pc
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_of eff.writes⟩)
    (fun v v' e d g => by
      simp only [DG] at g ⊢
      rw [d, e .r15 (by decide)]
      omega)

theorem s_22fS : StepOkS DG preTable 0x40122f := by
  intro h s w i u es inv src _ active step pc c
  have eff := gEff F4011a0P00.row40122f inv active step pc
  have k : Kept .r14 s u := kept_of_effect eff rfl
  have r14 := rv_addc (ctx := ctxOf s) (ctx' := ctxOf u) (r := .r14) (r0 := .rbx)
    (y := (0x3088 : BitVec 32).signExtend 64) eff.writes (k := 0x3088) (by decide +kernel)
  have rb := rbx_at_40122fS inv src active pc
  have fact : DG .ok12 (vals (ctxOf s)) := sourceReg (tbl := preTable) (by decide) c
  simp only [DG, vals] at fact
  refine land (next := 0x401236) (.reg .call) eff.rip (by decide)
    ?_
  show 16 ≤ rv (ctxOf u) .r15 ∧ rv (ctxOf u) .r15 < 0x100009 ∧
    rv (ctxOf u) .r12 = rv (ctxOf u) .r15 + 8 ∧ rv (ctxOf u) .r14 = 0x4510c8
  rw [rv_keep k .r15 (by decide), rv_keep k .r12 (by decide), r14, rb]
  exact ⟨fact.1, fact.2.1, fact.2.2, by decide⟩

set_option maxHeartbeats 4000000 in
theorem preSteps_other : ∀ a ∈ preSrc.erase 0x40122f, StepOk DG preTable a := by
  change ∀ a ∈ [0x40120e, 0x401212, 0x401219, 0x40121f, 0x401223, 0x401229, 0x40122c, 0x401236,
      0x40123d, 0x401245, 0x40124a, 0x40124d, 0x401250, 0x401253], StepOk DG preTable a
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨s_20e, s_212, jccStep preTable (.jcc32 3 0x44f4) 0x401219 3 none (some .lt), s_21f,
    jccStep preTable (.jcc32 2 0x45b4) 0x401223 2 none (some .ok), ?_, s_22c,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact keepStep preTable 0x401229 0x40122c .ok .r13
      (fun inv active step pc => by
        have eff := gEff F4011a0P00.row401229 inv active step pc
        exact ⟨eff.rip, kept_of_effect eff rfl⟩) (keepMove .ok .r13)
  · exact keepStep preTable 0x401236 0x40123d .call .rbx
      (fun inv active step pc => by
        have eff := gEff F4011a0P00.row401236 inv active step pc
        exact ⟨eff.rip, kept_of_effect eff rfl⟩) (keepMove .call .rbx)
  · exact keepStep preTable 0x40123d 0x401245 .call .rsi
      (fun inv active step pc => by
        have eff := gEff F4011a0P00.row40123d inv active step pc
        exact ⟨eff.rip, kept_of_effect eff rfl⟩) (keepMove .call .rsi)
  · exact keepStep preTable 0x401245 0x40124a .call .rcx
      (fun inv active step pc => by
        have eff := gEff F4011a0P00.row401245 inv active step pc
        exact ⟨eff.rip, kept_of_effect eff rfl⟩)
      (fun v v' e g => by
        simp only [DG] at g ⊢
        rw [e .r15 (by decide), e .r12 (by decide), e .r14 (by decide)]
        exact g)
  · exact keepStep preTable 0x40124a 0x40124d .call .rdi
      (fun inv active step pc => by
        have eff := gEff F4011a0P00.row40124a inv active step pc
        exact ⟨eff.rip, kept_of_effect eff rfl⟩) (keepMove .call .rdi)
  · exact keepStep preTable 0x40124d 0x401250 .call .rdx
      (fun inv active step pc => by
        have eff := gEff F4011a0P00.row40124d inv active step pc
        exact ⟨eff.rip, kept_of_effect eff rfl⟩) (keepMove .call .rdx)
  · exact keepStep preTable 0x401250 0x401253 .call .r8
      (fun inv active step pc => by
        have eff := gEff F4011a0P00.row401250 inv active step pc
        exact ⟨eff.rip, kept_of_effect eff rfl⟩) (keepMove .call .r8)
  · exact keepStep preTable 0x401253 0x401256 .call .r9
      (fun inv active step pc => by
        have eff := gEff F4011a0P00.row401253 inv active step pc
        exact ⟨eff.rip, kept_of_effect eff rfl⟩) (keepMove .call .r9)

theorem preStepsS : ∀ a ∈ preSrc, StepOkS DG preTable a := by
  intro a mem
  by_cases eq : a = 0x40122f
  · subst a
    exact s_22fS
  · exact StepOk.src (@preSteps_other a ((List.mem_erase_of_ne eq).2 mem))

/-! ### The checks of the first table -/

set_option maxRecDepth 200000 in
theorem preSweep : All.allEntries.all (intoOk preSrc (preTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem preCalls : successors.all (callBack preSrc (preTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem preOk : tableOk preTable = true := by decide +kernel

theorem preInvS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : Inv DG preTable s :=
  inv_ofS preTable preSrc preStepsS preSweep preCalls preOk inv src

/-! ### Across the call -/

/-- `r12`, `r14`, `r15` from `mov %r15,%r9` (`0x401253`) across the AES-GCM open call to its
continuation `0x40125b`. -/
def callRow : Row where
  anchors := [Span.at 0x401253]
  live := [⟨0x401256, 0x40125b, []⟩]
  regs := [.r12, .r14, .r15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem callRow_closed : callRow.closed = true := by kept_closed callRow

theorem callRow_holdsS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : callRow.Holds h s :=
  Row.holds_regs_src callRow callRow_closed (fun _ mem => by simp [callRow] at mem) rfl
    (fun _ mem => by simp [callRow] at mem) inv src

def AtContS : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP.toNat = 0x40125b →
    DG .call (vals (ctxOf s))

theorem atContS : AtContS := by
  intro h s w inv src active pc
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    callRow_holdsS inv src (ctxOf s) (here_of active)
      ⟨⟨0x401256, 0x40125b, []⟩, by simp [callRow], by show 0x401256 ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x40125b; omega, List.nil_prefix⟩
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [callRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have rip : e0.before.RIP = 0x401253 := pc_of_at rfl rfl lo hi
    have eff := gEff F4011a0P00.row401253 inv0 sel0 step (by rw [rip]; rfl)
    have c := clause_at (preInvS inv0 (src_prefix src eq)) sel0
    rw [show e0.before.RIP.toNat = 0x401253 by rw [rip]; rfl] at c
    have before : DG .call (vals (ctxOf e0.before)) := sourceReg (tbl := preTable) (by decide) c
    have kept : Kept .r9 e0.before e0.after := kept_of_effect eff rfl
    have fact := (keepMove .call .r9) _ _ (fun r ne => rv_keep kept r ne) before
    have r12 : rv (ctxOf s) .r12 = rv (ctxOf e0.after) .r12 :=
      congrArg BitVec.toNat (regs .r12 (by simp [callRow]))
    have r14 : rv (ctxOf s) .r14 = rv (ctxOf e0.after) .r14 :=
      congrArg BitVec.toNat (regs .r14 (by simp [callRow]))
    have r15 : rv (ctxOf s) .r15 = rv (ctxOf e0.after) .r15 :=
      congrArg BitVec.toNat (regs .r15 (by simp [callRow]))
    show 16 ≤ rv (ctxOf s) .r15 ∧ rv (ctxOf s) .r15 < 0x100009 ∧
      rv (ctxOf s) .r12 = rv (ctxOf s) .r15 + 8 ∧ rv (ctxOf s) .r14 = 0x4510c8
    rw [r12, r14, r15]
    exact fact
  · simp [callRow] at pmem

/-! ### The wipe -/

theorem s_25bS (cont : AtContS) : StepOkS DG postTable 0x40125b := by
  intro h s w i u es inv src _ active step pc _
  have eff := gEff F4011a0P00.row40125b inv active step pc
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have fact := cont inv src active pc
  refine land (next := 0x40125d) (.jcc 4 none (some .call)) eff.rip (by decide)
    ⟨fun _ => trivial, fun _ => ?_⟩
  exact (keepMove .call .rbx) _ _ (fun r ne => rv_keep k r ne) fact

theorem s_263 : StepOk DG postTable 0x401263 :=
  regStep postTable 0x401263 0x401266 .call .aset .rax (fun v => v .r14)
    (fun inv active step pc => by
      have eff := gEff F4011a0P00.row401263 inv active step pc
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_of eff.writes⟩)
    (fun v v' e d g => by
      simp only [DG] at g ⊢
      rw [d, e .r15 (by decide), e .r12 (by decide), e .r14 (by decide)]
      omega)

theorem s_266 : StepOk DG postTable 0x401266 := by
  intro h s w i u es inv _ active step pc c
  have eff := gEff F4011a0P00.row401266 inv active step pc
  have k : Kept .r12 s u := kept_of_effect eff rfl
  have r12 : (ctxOf u).get .r12 = (ctxOf s).get .r12 &&& (7 : BitVec 8).signExtend 64 :=
    eff.writes
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .r12 &&& (7 : BitVec 8).signExtend 64 == 0) := eff.flags.2.2.2.1
  have seven : (7 : BitVec 8).signExtend 64 = 7 := rfl
  have d' : rv (ctxOf u) .r12 = rv (ctxOf s) .r12 % 8 := by
    unfold rv
    rw [r12, seven, toNat_and_seven]
  have zero : Taken 4 (ctxOf u) ↔ rv (ctxOf u) .r12 = 0 := by
    rw [taken4]
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true ↔ _
    rw [zf, beq_iff_eq, ← r12]
    exact eq_zero_iff
  have fact : DG .aset (vals (ctxOf s)) := sourceReg (tbl := postTable) (by decide) c
  simp only [DG, vals] at fact
  obtain ⟨flo, fhi, c12, r14, ra⟩ := fact
  have a' := rv_keep k .rax (by decide)
  have f' := rv_keep k .r15 (by decide)
  have r' := rv_keep k .r14 (by decide)
  refine land (next := 0x40126a) (.jcc 4 (some .words) (some .tail0)) eff.rip (by decide)
    ⟨fun tk => ?_, fun nt => ?_⟩
  · have z := zero.mp tk
    show 16 ≤ rv (ctxOf u) .r15 ∧ rv (ctxOf u) .r15 < 0x100009 ∧ rv (ctxOf u) .r14 = 0x4510c8 ∧
      rv (ctxOf u) .rax = 0x4510c8 + rv (ctxOf u) .r15 % 8
    rw [a', f', r']
    exact ⟨flo, fhi, r14, by omega⟩
  · have z : rv (ctxOf u) .r12 ≠ 0 := fun e => nt (zero.mpr e)
    show 16 ≤ rv (ctxOf u) .r15 ∧ rv (ctxOf u) .r15 < 0x100009 ∧ rv (ctxOf u) .r14 = 0x4510c8 ∧
      rv (ctxOf u) .r12 = rv (ctxOf u) .r15 % 8 ∧ 1 ≤ rv (ctxOf u) .r12
    rw [f', r']
    exact ⟨flo, fhi, r14, by omega, by omega⟩

theorem s_26c : StepOk DG postTable 0x40126c :=
  regStep postTable 0x40126c 0x40126f .tail0 .tail .rax (fun v => v .r14)
    (fun inv active step pc => by
      have eff := gEff F4011a0P00.row40126c inv active step pc
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_of eff.writes⟩)
    (fun v v' e d g => by
      simp only [DG] at g ⊢
      rw [d, e .r15 (by decide), e .r12 (by decide), e .r14 (by decide)]
      omega)

theorem s_273 : StepOk DG postTable 0x401273 :=
  regStep postTable 0x401273 0x401276 .tail .tailInc .rax
    (fun v => (v .rax + 1) % 0x10000000000000000)
    (fun inv active step pc => by
      have eff := gEff F4011a0P00.row401273 inv active step pc
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_addc (y := 1) eff.writes rfl⟩)
    (fun v v' e d g => by
      simp only [DG] at g ⊢
      rw [d, e .r15 (by decide), e .r12 (by decide), e .r14 (by decide)]
      omega)

theorem s_276 : StepOk DG postTable 0x401276 := by
  intro h s w i u es inv _ active step pc c
  have eff := gEff F4011a0P00.row401276 inv active step pc
  have k : Kept .r12 s u := kept_of_effect eff rfl
  have r12 : (ctxOf u).get .r12 = (ctxOf s).get .r12 - 1 := eff.writes
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((ctxOf s).get .r12 - 1 == 0) :=
    eff.flags.2.2.2.1
  have fact : DG .tailInc (vals (ctxOf s)) := sourceReg (tbl := postTable) (by decide) c
  simp only [DG, vals] at fact
  obtain ⟨flo, fhi, r14, c1, sum, alo⟩ := fact
  have d' : rv (ctxOf u) .r12 = rv (ctxOf s) .r12 - 1 := rv_subOne r12 c1
  have a' := rv_keep k .rax (by decide)
  have f' := rv_keep k .r15 (by decide)
  have r' := rv_keep k .r14 (by decide)
  have zero : Taken 5 (ctxOf u) ↔ rv (ctxOf u) .r12 ≠ 0 := by
    rw [taken5]
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false ↔ _
    rw [zf, beq_eq_false_iff_ne, ← r12, ne_eq, ne_eq, eq_zero_iff]
  refine land (next := 0x401279) (.jcc 5 (some .tail) (some .words)) eff.rip (by decide)
    ⟨fun tk => ?_, fun nt => ?_⟩
  · have z := zero.mp tk
    show 16 ≤ rv (ctxOf u) .r15 ∧ rv (ctxOf u) .r15 < 0x100009 ∧ rv (ctxOf u) .r14 = 0x4510c8 ∧
      1 ≤ rv (ctxOf u) .r12 ∧
      rv (ctxOf u) .rax + rv (ctxOf u) .r12 = 0x4510c8 + rv (ctxOf u) .r15 % 8 ∧
      0x4510c8 ≤ rv (ctxOf u) .rax
    rw [a', f', r']
    exact ⟨flo, fhi, r14, by omega, by omega, by omega⟩
  · have z : rv (ctxOf u) .r12 = 0 := Classical.byContradiction fun ne => nt (zero.mpr ne)
    show 16 ≤ rv (ctxOf u) .r15 ∧ rv (ctxOf u) .r15 < 0x100009 ∧ rv (ctxOf u) .r14 = 0x4510c8 ∧
      rv (ctxOf u) .rax = 0x4510c8 + rv (ctxOf u) .r15 % 8
    rw [a', f', r']
    exact ⟨flo, fhi, r14, by omega⟩

theorem s_27b : StepOk DG postTable 0x40127b :=
  regStep postTable 0x40127b 0x40127e .words .word .r14
    (fun v => (v .r14 + v .r15) % 0x10000000000000000)
    (fun inv active step pc => by
      have eff := gEff F4011a0P00.row40127b inv active step pc
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_addr eff.writes⟩)
    (fun v v' e d g => by
      simp only [DG] at g ⊢
      rw [d, e .rax (by decide)]
      omega)

theorem s_29f : StepOk DG postTable 0x40129f :=
  regStep postTable 0x40129f 0x4012a3 .word .wordAdded .rax
    (fun v => (v .rax + 8) % 0x10000000000000000)
    (fun inv active step pc => by
      have eff := gEff F4011a0P00.row40129f inv active step pc
      exact ⟨eff.rip, kept_of_effect eff rfl,
        fun _ => rv_addc (y := (0x8 : BitVec 8).signExtend 64) eff.writes
          (by decide +kernel)⟩)
    (fun v v' e d g => by
      simp only [DG] at g ⊢
      rw [d, e .r14 (by decide)]
      omega)

theorem s_2a3 : StepOk DG postTable 0x4012a3 := by
  intro h s w i u es inv _ active step pc c
  have eff := gEff F4011a0P00.row4012a3 inv active step pc
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rax - (ctxOf s).get .r14 == 0) := eff.flags.2.2.2.1
  have fact : DG .wordAdded (vals (ctxOf s)) := sourceReg (tbl := postTable) (by decide) c
  simp only [DG, vals] at fact
  obtain ⟨rhi, ar, md, alo⟩ := fact
  refine land (next := 0x4012a6) (.jcc 5 (some .word) none) eff.rip (by decide)
    ⟨fun tk => ?_, fun _ => trivial⟩
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := (taken5 _).mp tk
  rw [zf, beq_eq_false_iff_ne, ne_eq, sub_eq_zero_iff] at z
  have ne : rv (ctxOf s) .rax ≠ rv (ctxOf s) .r14 := fun eq => z (BitVec.eq_of_toNat_eq eq)
  show rv (ctxOf u) .r14 ≤ 0x5510d1 ∧ rv (ctxOf u) .rax + 8 ≤ rv (ctxOf u) .r14 ∧
    (rv (ctxOf u) .r14 - rv (ctxOf u) .rax) % 8 = 0 ∧ 0x4510c8 ≤ rv (ctxOf u) .rax
  rw [rv_keep k .rax (by decide), rv_keep k .r14 (by decide)]
  exact ⟨rhi, by omega, md, alo⟩

/-- A row that writes no register the facts read. -/
theorem keepRow (row : GateEffectSite) (a : Nat) (next : BitVec 64) (sh : DS)
    (d : X86.Syntax.Reg := .rbx)
    (out : d ∉ [X86.Syntax.Reg.rax, .rcx, .r12, .r14, .r15] := by decide)
    (rowpc : row.pc.toNat = a := by rfl)
    (rip : ∀ st, (row.effect st).rip = next := by intro _; rfl)
    (only : ∀ st, writesOnly (row.effect st).components d = true := by intro _; rfl)
    (look : postTable.lookup a = some (.reg sh) := by decide)
    (lookN : postTable.lookup next.toNat = some (.reg sh) := by decide) :
    StepOk DG postTable a :=
  keepStep postTable a next sh d
    (fun inv active step pc => by
      have eff := gEff row inv active step (pc.trans rowpc.symm)
      exact ⟨eff.rip.trans (rip _), kept_of_effect eff (only _)⟩)
    (keepMove sh d out) look lookN

set_option maxHeartbeats 4000000 in
theorem postSteps_other : ∀ a ∈ postSrc.erase 0x40125b, StepOk DG postTable a := by
  change ∀ a ∈ [0x40125d, 0x401263, 0x401266, 0x40126a, 0x40126c, 0x40126f, 0x401270, 0x401273,
      0x401276, 0x401279, 0x40127b, 0x40127e, 0x401280, 0x401283, 0x401287, 0x40128b,
      0x40128f, 0x401293, 0x401297, 0x40129b, 0x40129f, 0x4012a3, 0x4012a6], StepOk DG postTable a
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨jccStep postTable (.jcc32 4 0x1e7d) 0x40125d 4 none (some .call),
    s_263, s_266,
    jccStep postTable (.jcc8 4 0x0f) 0x40126a 4 (some .words) (some .tail0),
    s_26c,
    keepRow F4011a0P00.row40126f 0x40126f 0x401270 .tail,
    keepRow F4011a0P00.row401270 0x401270 0x401273 .tail,
    s_273, s_276,
    jccStep postTable (.jcc8 5 0xf5) 0x401279 5 (some .tail) (some .words),
    s_27b,
    keepRow F4011a0P00.row40127e 0x40127e 0x401280 .word,
    keepRow F4011a0P00.row401280 0x401280 0x401283 .word,
    keepRow F4011a0P00.row401283 0x401283 0x401287 .word,
    keepRow F4011a0P00.row401287 0x401287 0x40128b .word,
    keepRow F4011a0P00.row40128b 0x40128b 0x40128f .word,
    keepRow F4011a0P00.row40128f 0x40128f 0x401293 .word,
    keepRow F4011a0P00.row401293 0x401293 0x401297 .word,
    keepRow F4011a0P00.row401297 0x401297 0x40129b .word,
    keepRow F4011a0P00.row40129b 0x40129b 0x40129f .word,
    s_29f, s_2a3,
    jccStep postTable (.jcc8 5 0xd8) 0x4012a6 5 (some .word) none⟩

theorem postStepsS (cont : AtContS) : ∀ a ∈ postSrc, StepOkS DG postTable a := by
  intro a mem
  by_cases eq : a = 0x40125b
  · subst a
    exact s_25bS cont
  · exact StepOk.src (@postSteps_other a ((List.mem_erase_of_ne eq).2 mem))

/-! ### The checks of the second table -/

set_option maxRecDepth 200000 in
theorem postSweep : All.allEntries.all (intoOk postSrc (postTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem postCalls : successors.all (callBack postSrc (postTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem postOk : tableOk postTable = true := by decide +kernel

theorem postInvS {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : Inv DG postTable s :=
  inv_ofS postTable postSrc (postStepsS atContS) postSweep postCalls postOk inv src

/-! ### The stores -/

theorem store_withinS {pc k : BitVec 64} (spec : WriteSpec pc (.regDisp 0 k 1)) (sh : DS)
    (kn : Nat) (bnd : ∀ v, DG sh v → 0x4510c8 ≤ v .rax + kn ∧ v .rax + kn + 1 ≤ 0x5510d1)
    (look : postTable.lookup pc.toNat = some (.reg sh) := by decide)
    (kv : k.toNat = kn := by rfl) : StoreWithinOf SourceFacts pc.toNat 0x4510c8 0x5510d1 :=
  within_regDisp_of spec (fun {h s w} inv src active at_ => by
    have c := clause_at (postInvS inv src) active
    rw [at_] at c
    have b := bnd _ (sourceReg look c)
    have g : (gpr64 s 0).toNat = rv (ctxOf s) .rax := rfl
    rw [g, kv]
    exact b) (by decide)

theorem tailIn : ∀ v, DG .tail v → 0x4510c8 ≤ v .rax + 0 ∧ v .rax + 0 + 1 ≤ 0x5510d1 := by
  intro v g
  simp only [DG] at g
  omega

theorem wordIn (kn : Nat) (le : kn ≤ 7) :
    ∀ v, DG .word v → 0x4510c8 ≤ v .rax + kn ∧ v .rax + kn + 1 ≤ 0x5510d1 := by
  intro v g
  simp only [DG] at g
  omega

def storePCs : List Nat :=
  [0x401270, 0x401280, 0x401283, 0x401287, 0x40128b, 0x40128f, 0x401293, 0x401297, 0x40129b]

/-- Every store of the decrypt-failure wipe lies in `[0x4510c8, 0x5510d1)`. -/
theorem decrypt_withinS : ∀ pc ∈ storePCs, StoreWithinOf SourceFacts pc 0x4510c8 0x5510d1 := by
  intro pc mem
  simp only [storePCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact store_withinS W4011a0P00.write401270 .tail 0 tailIn
  · exact store_withinS W4011a0P00.write401280 .word 0 (wordIn 0 (by decide))
  · exact store_withinS W4011a0P00.write401283 .word 1 (wordIn 1 (by decide))
  · exact store_withinS W4011a0P00.write401287 .word 2 (wordIn 2 (by decide))
  · exact store_withinS W4011a0P00.write40128b .word 3 (wordIn 3 (by decide))
  · exact store_withinS W4011a0P00.write40128f .word 4 (wordIn 4 (by decide))
  · exact store_withinS W4011a0P00.write401293 .word 5 (wordIn 5 (by decide))
  · exact store_withinS W4011a0P00.write401297 .word 6 (wordIn 6 (by decide))
  · exact store_withinS W4011a0P00.write40129b .word 7 (wordIn 7 (by decide))

end Decrypt
end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
