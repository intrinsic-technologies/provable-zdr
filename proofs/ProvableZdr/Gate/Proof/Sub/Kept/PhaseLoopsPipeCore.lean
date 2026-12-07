import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalkCore
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400260
import ProvableZdr.Gate.Census.Rows.F400260
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P10

/-! # The pipe-close loop of `gate_phase`: table, steps and the source-facts walk

The walk `pipeTable` of `PhaseLoopsPipe.lean`, its two kept-since rows (`pipeRow`, `closeRow`) and
every step lemma, below `Machine/Invariant.lean`. The three steps that read a row or the top frame
(`s_994`, `s_272`, `s_a2d`) are here in their source-facts forms (`s_994S`, `s_272S`, `s_a2dS`,
through `Row.holds_regs_src`, `Session.Src.rbx_at` and `ret_topS`), so `pipeInvS` gives the walk's
invariant from `SourceFacts`. `PhaseLoopsPipeRows.lean` and `PhaseLoopsPipe.lean` keep the forms
through the invariant (`pipe_regs`, `close_regs`, `s_994`, `s_272`, `s_a2d`, `pipeInv`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus Census.Prov
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Pid1Entries (Taken intoOk)
open Pid1Entries.Tail (Ctx ctxOf rv rv_keep mem_of_lookup eq_zero_iff sub_eq_zero_iff taken4
  taken5)
open PhaseSrc (here_of anchor_step pc_of_at)

namespace Pipe

/-! ### The rows -/

/-- `r14`, `rbx` from `0x402be7` to the pipe-close loop. -/
def pipeRow : Row where
  anchors := [Span.at 0x402be7]
  live := [⟨0x402bee, 0x402d1b, []⟩, ⟨0x4032c7, 0x403415, []⟩, ⟨0x4036a8, 0x40375b, []⟩,
    ⟨0x40398d, 0x4039c2, []⟩, ⟨0x4066d0, 0x406714, [0x402bfc]⟩,
    ⟨0x400100, 0x400117, [0x402c16]⟩, ⟨0x400100, 0x400117, [0x402c2e]⟩,
    ⟨0x400100, 0x400117, [0x402c3f]⟩, ⟨0x4066d0, 0x406714, [0x402c62]⟩,
    ⟨0x400160, 0x400170, [0x403379]⟩, ⟨0x400220, 0x400234, [0x403409]⟩,
    ⟨0x400310, 0x40032a, [0x4036db]⟩, ⟨0x400280, 0x400297, [0x40399c]⟩,
    ⟨0x400260, 0x400272, [0x4039c2]⟩]
  regs := [.r14, .rbx]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pipeRow_closed : pipeRow.closed = true := by kept_closed pipeRow

/-- `pipe_regs` from the source facts. -/
theorem pipe_regs_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s)
    (on : ∃ p ∈ pipeRow.live, onSpan h (ctxOf s) p) :
    rv (ctxOf s) .r14 = 0x451080 ∧ rv (ctxOf s) .rbx = 0x44e040 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_regs_src pipeRow pipeRow_closed (fun _ mem => by simp [pipeRow] at mem) rfl
      (fun _ mem => by simp [pipeRow] at mem) inv sf (ctxOf s) (here_of active) on
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [pipeRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have rip : e0.before.RIP = 0x402be7 := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x402be7 := by rw [rip]; rfl
    have eff := fEff F4011a0P06.row402be7 inv0 sel0 step n
    have k : Kept .r14 e0.before e0.after := kept_of_effect eff rfl
    have r14 : (ctxOf e0.after).get .r14 =
        (ctxOf e0.before).get .rbx + (0x3040 : BitVec 32).signExtend 64 := eff.writes
    have rb := Session.Src.rbx_at _ (Nat.le_refl _) inv0 (src_prefix sf eq) (ctxOf e0.before)
      (here_of sel0) ⟨⟨0x402bdf, 0x4030d6, []⟩, by decide +kernel,
        by show 0x402bdf ≤ e0.before.RIP.toNat; omega,
        by show e0.before.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
    have rb0 : (ctxOf e0.before).get .rbx = 0x44e040 := rb
    have r14' : rv (ctxOf s) .r14 = rv (ctxOf e0.after) .r14 :=
      congrArg BitVec.toNat (regs .r14 (by simp [pipeRow]))
    have rbx' : rv (ctxOf s) .rbx = rv (ctxOf e0.after) .rbx :=
      congrArg BitVec.toNat (regs .rbx (by simp [pipeRow]))
    refine ⟨?_, ?_⟩
    · rw [r14']
      unfold rv
      rw [r14, rb0]
      decide +kernel
    · rw [rbx', rv_keep k .rbx (by decide)]
      unfold rv
      rw [rb0]
      rfl
  · simp [pipeRow] at pmem

/-- `r12`–`r15`, `rbx` across the `close` call `0x403a28`. -/
def closeRow : Row where
  anchors := [Span.at 0x403a23]
  live := [⟨0x403a26, 0x403a2d, []⟩, ⟨0x400220, 0x400234, [0x403a28]⟩]
  regs := [.r12, .r13, .r14, .r15, .rbx]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closeRow_closed : closeRow.closed = true := by kept_closed closeRow

/-- `close_regs` from the source facts. -/
theorem close_regs_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s)
    (pc : s.RIP.toNat = 0x403a2d) :
    ∃ h0 e0 rest, h = h0 ++ e0 :: rest ∧ Control.selected e0.before ∧
      e0.before.RIP.toNat = 0x403a23 ∧
      ∀ r ∈ closeRow.regs, rv (ctxOf s) r = rv (ctxOf e0.before) r := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_regs_src closeRow closeRow_closed (fun _ mem => by simp [closeRow] at mem) rfl
      (fun _ mem => by simp [closeRow] at mem) inv sf (ctxOf s) (here_of active)
      ⟨⟨0x403a26, 0x403a2d, []⟩, by simp [closeRow], by show 0x403a26 ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x403a2d; omega, List.nil_prefix⟩
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [closeRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    subst pmem
    have rip : e0.before.RIP = 0x403a23 := pc_of_at rfl rfl lo hi
    have n : e0.before.RIP.toNat = 0x403a23 := by rw [rip]; rfl
    have eff := fEff F4011a0P10.row403a23 inv0 sel0 step n
    have k : Kept .rdi e0.before e0.after := kept_of_effect eff rfl
    refine ⟨h0, e0, rest, eq, sel0, n, fun r mem => ?_⟩
    have ne : r ≠ .rdi := by
      simp only [closeRow, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [← rv_keep k r ne]
    exact congrArg BitVec.toNat (regs r mem)
  · simp [closeRow] at pmem

/-! ### Facts -/

/-- `x` is `0` or one of the words `0x451080`, `0x451084`, `0x451088`. -/
def A (x : Nat) : Prop := x = 0 ∨ (0x451080 ≤ x ∧ x ≤ 0x451088 ∧ x % 4 = 0)

/-- The loop's registers: `r14` the array, `rbx` its fourth word, the cursors `r15` and `r12`. -/
def Bv (v : Vals) : Prop :=
  v .r14 = 0x451080 ∧ v .rbx = 0x451088 ∧ 0x10 ≤ v .r15 ∧ v .r15 ≤ 0x18 ∧
    v .r15 % 4 = 0 ∧ 8 ≤ v .r12 ∧ v .r12 ≤ 0x10 ∧ v .r12 % 4 = 0

inductive PS
  | e0 | e1 | e2 | e3 | head | nz | pa | st | post | b | bA13 | ne | ax | r12ne | ax12 | ax12b
  deriving DecidableEq

def PG : PS → Vals → Prop
  | .e0, v => v .r14 = 0x451080 ∧ v .rbx = 0x44e040
  | .e1, v => v .r14 = 0x451080 ∧ v .rbx = 0x451088
  | .e2, v => v .r14 = 0x451080 ∧ v .rbx = 0x451088 ∧ v .r15 = 0x10
  | .e3, v => v .r14 = 0x451080 ∧ v .rbx = 0x451088 ∧ v .r15 = 0x10 ∧ v .r12 = 8
  | .head, v => Bv v ∧ A (v .rax)
  | .nz, v => Bv v ∧ A (v .rax) ∧ v .rax ≠ 0
  | .pa, v => Bv v ∧ 0x451080 ≤ v .rax ∧ v .rax ≤ 0x451084 ∧ v .rax % 4 = 0
  | .st, v => Bv v ∧ 0x451080 ≤ v .rax ∧ v .rax ≤ 0x451094 ∧ A (v .r13) ∧ v .rax % 4 = 0
  | .post, v => Bv v ∧ A (v .r13) ∧ v .rax = v .r13
  | .b, v => Bv v
  | .bA13, v => Bv v ∧ A (v .r13)
  | .ne, v => Bv v ∧ A (v .r13) ∧ v .r15 ≠ 0x18
  | .ax, v => Bv v ∧ A (v .r13) ∧ v .r15 ≠ 0x18 ∧ v .rax = v .r14 + v .r15
  | .r12ne, v => Bv v ∧ v .r12 ≠ 0x10
  | .ax12, v => Bv v ∧ v .r12 ≠ 0x10 ∧ v .rax = v .r14 + v .r12
  | .ax12b, v => Bv v ∧ 0x451080 ≤ v .rax ∧ v .rax ≤ 0x451094 ∧ v .rax % 4 = 0

theorem PG_congr (sh : PS) (v v' : Vals)
    (e : ∀ r ∈ [X86.Syntax.Reg.rax, .r12, .r13, .r14, .r15, .rbx], v' r = v r) (g : PG sh v) :
    PG sh v' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨ea, e12, e13, e14, e15, eb⟩ := e
  cases sh <;> simp only [PG, Bv, A, ea, e12, e13, e14, e15, eb] at g ⊢ <;> exact g

theorem keepMove (sh : PS) (d : X86.Syntax.Reg)
    (out : d ∉ [X86.Syntax.Reg.rax, .r12, .r13, .r14, .r15, .rbx] := by decide) :
    ∀ v v' : Vals, (∀ r, r ≠ d → v' r = v r) → PG sh v → PG sh v' :=
  fun v v' e g => PG_congr sh v v' (fun r mem => e r (by rintro rfl; exact out mem)) g

/-! ### The table -/

def pipeTable : Table PS := [
  (0x403997, .jcc 4 (some .e0) none), (0x4039c7, .reg .e0), (0x4039ce, .reg .e1),
  (0x4039d4, .reg .e2), (0x4039da, .reg .e3), (0x4039dd, .reg .e3), (0x4039e0, .reg .head),
  (0x4039e4, .jcc 4 (some .head) (some .head)), (0x4039e6, .reg .head), (0x4039e9, .reg .head),
  (0x4039ec, .jcc 4 (some .b) (some .nz)), (0x4039ee, .reg .nz),
  (0x4039f1, .jcc 4 (some .b) (some .pa)), (0x4039f3, .reg .pa), (0x4039f7, .reg .st),
  (0x403a00, .reg .head), (0x403a03, .reg .bA13), (0x403a07, .jcc 4 none (some .ne)),
  (0x403a0d, .reg .ne), (0x403a11, .reg .ax), (0x403a15, .reg .st), (0x403a17, .reg .st),
  (0x403a1a, .reg .st), (0x403a20, .reg .st), (0x403a23, .reg .post),
  (0x403a26, .jcc 8 (some .head) none), (0x403a30, .reg .head), (0x403a40, .reg .b),
  (0x403a44, .jcc 5 (some .r12ne) (some .b)), (0x403a46, .reg .b), (0x403a49, .reg .bA13),
  (0x403a4d, .jcc 5 (some .ne) none), (0x403a54, .reg .r12ne), (0x403a58, .reg .ax12),
  (0x403a5c, .reg .ax12b), (0x403a5f, .reg .st)]

def pipeSrc : List Nat :=
  [0x403994, 0x400272, 0x403997, 0x4039c7, 0x4039ce, 0x4039d4, 0x4039da, 0x4039dd, 0x4039e0,
   0x4039e4, 0x4039e6, 0x4039e9, 0x4039ec, 0x4039ee, 0x4039f1, 0x4039f3, 0x4039f7, 0x403a00,
   0x403a03, 0x403a07, 0x403a0d, 0x403a11, 0x403a15, 0x403a17, 0x403a1a, 0x403a20, 0x403a23,
   0x403a26, 0x403a2d, 0x403a30, 0x403a40, 0x403a44, 0x403a46, 0x403a49, 0x403a4d, 0x403a54,
   0x403a58, 0x403a5c, 0x403a5f]

/-! ### Small facts -/

theorem rv_of {ctx ctx' : Ctx} {r r0 : X86.Syntax.Reg} (val : ctx'.get r = ctx.get r0) :
    rv ctx' r = rv ctx r0 := by
  unfold rv; rw [val]

theorem rv_addc {ctx ctx' : Ctx} {r r0 : X86.Syntax.Reg} {y : BitVec 64} {k : Nat}
    (val : ctx'.get r = ctx.get r0 + y) (hy : y.toNat = k) :
    rv ctx' r = (rv ctx r0 + k) % 0x10000000000000000 := by
  unfold rv; rw [val, BitVec.toNat_add, hy]

theorem rv_lea {ctx ctx' : Ctx} {r r0 r1 : X86.Syntax.Reg}
    (val : ctx'.get r = ctx.get r0 + (ctx.get r1 <<< 0) + 0) :
    rv ctx' r = (rv ctx r0 + rv ctx r1) % 0x10000000000000000 := by
  unfold rv
  rw [val, BitVec.shiftLeft_zero, BitVec.toNat_add, BitVec.toNat_add]
  have z : (0 : BitVec 64).toNat = 0 := rfl
  rw [z]
  omega

theorem rv_xor {ctx ctx' : Ctx} {r : X86.Syntax.Reg}
    (val : ctx'.get r = ((ctx.get r).setWidth 32 ^^^ (ctx.get r).setWidth 32).setWidth 64) :
    rv ctx' r = 0 := by
  unfold rv; rw [val, BitVec.xor_self]; rfl

/-- `ZF` clear after `cmp r, imm8`: `r ≠ imm`. -/
theorem ne_of_cmp8 {u : KernelState} {x : BitVec 64} {imm : BitVec 8} {n : Nat}
    (zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (x - imm.signExtend 64 == 0))
    (clear : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false)
    (hn : (imm.signExtend 64).toNat = n) : x.toNat ≠ n := by
  rw [zf, beq_eq_false_iff_ne, ne_eq, sub_eq_zero_iff] at clear
  intro eq
  exact clear (BitVec.eq_of_toNat_eq (eq.trans hn.symm))

theorem zf_clear_of_not4 {u : KernelState} (nt : ¬ Taken 4 (ctxOf u)) :
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := by
  cases e : (StatusFlags.ofRFLAGS u.RFLAGS).ZF with
  | false => rfl
  | true => exact absurd ((taken4 (ctxOf u)).mpr e) nt

/-! ### The steps -/

/-- A step that writes no register the facts read, into a `.reg` entry of the same shape. -/
theorem keepRow (row : FastEffectSite) (a : Nat) (next : BitVec 64) (sh : PS)
    (d : X86.Syntax.Reg := .rdi)
    (out : d ∉ [X86.Syntax.Reg.rax, .r12, .r13, .r14, .r15, .rbx] := by decide)
    (rowpc : row.pc.toNat = a := by rfl)
    (rip : ∀ st, (row.effect st).rip = next := by intro _; rfl)
    (only : ∀ st, writesOnly (row.effect st).components d = true := by intro _; rfl)
    (look : pipeTable.lookup a = some (.reg sh) := by decide)
    (lookN : pipeTable.lookup next.toNat = some (.reg sh) := by decide) :
    StepOk PG pipeTable a :=
  keepStep pipeTable a next sh d
    (fun inv active step pc => by
      have eff := fEff row inv active step (pc.trans rowpc.symm)
      exact ⟨eff.rip.trans (rip _), kept_of_effect eff (only _)⟩)
    (keepMove sh d out) look lookN

/-- `s_994` from the source facts. -/
theorem s_994S : StepOkS PG pipeTable 0x403994 := by
  intro h s w i u es inv sf _ active step pc _
  have eff := fEff F4011a0P10.row403994 inv active step pc
  have k : Kept .rdi s u := kept_of_effect eff rfl
  have regs := pipe_regs_src inv sf active ⟨⟨0x40398d, 0x4039c2, []⟩, by simp [pipeRow],
    by show 0x40398d ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x4039c2; omega,
    List.nil_prefix⟩
  refine land (next := 0x403997) (.jcc 4 (some .e0) none) eff.rip (by decide)
    ⟨fun _ => ?_, fun _ => trivial⟩
  show rv (ctxOf u) .r14 = 0x451080 ∧ rv (ctxOf u) .rbx = 0x44e040
  rw [rv_keep k .r14 (by decide), rv_keep k .rbx (by decide)]
  exact regs

/-- A CALL whose continuation is in the table is `call 0x400260` at `0x4039c2`. -/
def contRow (tgts : List Nat) (row : Nat × Flow) : Bool :=
  match row.2 with
  | .call _ c => !tgts.contains c || (row.1 == 0x4039c2 && c == 0x4039c7)
  | _ => true

set_option maxRecDepth 200000 in
theorem pipeCont : successors.all (contRow (pipeTable.map Prod.fst)) = true := by
  decide +kernel

/-- `s_272` from the source facts. -/
theorem s_272S : StepOkS PG pipeTable 0x400272 := by
  intro h s w i u es inv sf _ active step pc _
  cases look : pipeTable.lookup u.RIP.toNat with
  | none => exact landNone look
  | some sh =>
    have at_ : s.RIP = 0x400272 := BitVec.eq_of_toNat_eq pc
    obtain ⟨_, _, ret, urip⟩ := F400260.step400272 inv active at_ step
    obtain ⟨f, tail, head, top⟩ := ret_topS inv sf active ret
    obtain ⟨_, _, _, cont⟩ := frame_fn inv (head ▸ List.mem_cons_self)
    have landed : u.RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by
      rw [urip, top]; exact cont
    have reached : ReleasePC.reached s.RIP.toNat = true := by rw [pc]; decide +kernel
    have callMem := selected_top_frame_flow inv (parts_of_src sf) (past_of_src sf) active
      reached head
    have tgt : u.RIP.toNat ∈ pipeTable.map Prod.fst :=
      List.mem_map.mpr ⟨_, mem_of_lookup look, rfl⟩
    have ok := List.all_eq_true.mp pipeCont _ callMem
    simp only [contRow] at ok
    rw [← landed, List.contains_iff_mem.mpr tgt] at ok
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨site, u7⟩ := ok
    have chain : [0x4039c2] <+: callSites h := by
      refine ⟨tail.map fun f => f.edge.before.RIP.toNat, ?_⟩
      simp only [callSites, head, List.map_cons, List.singleton_append]
      exact congrArg (· :: _) site.symm
    have regs := pipe_regs_src inv sf active ⟨⟨0x400260, 0x400272, [0x4039c2]⟩, by simp [pipeRow],
      by show 0x400260 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x400272; omega, chain⟩
    have rs := RegRows.R400260.reg400272 inv active pc step
    have r14 : rv (ctxOf u) .r14 = rv (ctxOf s) .r14 :=
      congrArg BitVec.toNat (rs .r14 (by decide))
    have rbx : rv (ctxOf u) .rbx = rv (ctxOf s) .rbx :=
      congrArg BitVec.toNat (rs .rbx (by decide))
    refine land (next := 0x4039c7) (.reg .e0) (BitVec.eq_of_toNat_eq u7) (by decide) ?_
    show rv (ctxOf u) .r14 = 0x451080 ∧ rv (ctxOf u) .rbx = 0x44e040
    rw [r14, rbx]
    exact regs

theorem s_9c7 : StepOk PG pipeTable 0x4039c7 :=
  regStep pipeTable 0x4039c7 0x4039ce .e0 .e1 .rbx
    (fun v => (v .rbx + 0x3048) % 0x10000000000000000)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row4039c7 inv active step pc
      have v : (ctxOf u).get .rbx = (ctxOf s).get .rbx + (0x3048 : BitVec 32).signExtend 64 :=
        eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_addc v (by decide +kernel)⟩)
    (fun v v' e d g => by
      have := e .r14 (by decide)
      simp only [PG] at g ⊢
      omega)

theorem s_9ce : StepOk PG pipeTable 0x4039ce :=
  regStep pipeTable 0x4039ce 0x4039d4 .e1 .e2 .r15 (fun _ => 0x10)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row4039ce inv active step pc
      have v : (ctxOf u).get .r15 = (0x10 : BitVec 32).setWidth 64 := eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => by unfold rv; rw [v]; rfl⟩)
    (fun v v' e d g => by
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      simp only [PG] at g ⊢
      omega)

theorem s_9d4 : StepOk PG pipeTable 0x4039d4 :=
  regStep pipeTable 0x4039d4 0x4039da .e2 .e3 .r12 (fun _ => 8)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row4039d4 inv active step pc
      have v : (ctxOf u).get .r12 = (0x8 : BitVec 32).setWidth 64 := eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => by unfold rv; rw [v]; rfl⟩)
    (fun v v' e d g => by
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r15 (by decide)
      simp only [PG] at g ⊢
      omega)

theorem s_9dd : StepOk PG pipeTable 0x4039dd :=
  regStep pipeTable 0x4039dd 0x4039e0 .e3 .head .rax (fun v => v .r14)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row4039dd inv active step pc
      have v : (ctxOf u).get .rax = (ctxOf s).get .r14 := eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_of v⟩)
    (fun v v' e d g => by
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r15 (by decide)
      have := e .r12 (by decide)
      simp only [PG, Bv, A] at g ⊢
      omega)

/-- `test $1,%bpl` into the `je`, whose arms both keep the head's fact. -/
theorem s_9e0 : StepOk PG pipeTable 0x4039e0 := by
  intro h s w i u es inv _ active step pc c
  have eff := fEff F4011a0P10.row4039e0 inv active step pc
  have k : Kept .rdi s u := kept_of_effect eff rfl
  have g := (keepMove .head .rdi) _ _ (fun r ne => rv_keep k r ne)
    (sourceReg (tbl := pipeTable) (by decide) c)
  exact land (next := 0x4039e4) (.jcc 4 (some .head) (some .head)) eff.rip (by decide)
    ⟨fun _ => g, fun _ => g⟩

theorem s_9e9 : StepOk PG pipeTable 0x4039e9 := by
  intro h s w i u es inv _ active step pc c
  have eff := fEff F4011a0P10.row4039e9 inv active step pc
  have k : Kept .rdi s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rax &&& (ctxOf s).get .rax == 0) := eff.flags.2.2.2.1
  have g := (keepMove .head .rdi) _ _ (fun r ne => rv_keep k r ne)
    (sourceReg (tbl := pipeTable) (by decide) c)
  simp only [PG] at g
  refine land (next := 0x4039ec) (.jcc 4 (some .b) (some .nz)) eff.rip (by decide)
    ⟨fun _ => g.1, fun nt => ⟨g.1, g.2, fun z => nt ?_⟩⟩
  have z' : rv (ctxOf u) .rax = 0 := z
  rw [rv_keep k .rax (by decide)] at z'
  rw [taken4]
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true
  rw [zf, BitVec.and_self, beq_iff_eq, eq_zero_iff]
  exact z'

theorem s_9ee : StepOk PG pipeTable 0x4039ee := by
  intro h s w i u es inv _ active step pc c
  have eff := fEff F4011a0P10.row4039ee inv active step pc
  have k : Kept .rdi s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rax - (ctxOf s).get .rbx == 0) := eff.flags.2.2.2.1
  have g := (keepMove .nz .rdi) _ _ (fun r ne => rv_keep k r ne)
    (sourceReg (tbl := pipeTable) (by decide) c)
  simp only [PG, Bv, A] at g
  have ra := rv_keep k .rax (by decide)
  have rb := rv_keep k .rbx (by decide)
  refine land (next := 0x4039f1) (.jcc 4 (some .b) (some .pa)) eff.rip (by decide)
    ⟨fun _ => ?_, fun nt => ?_⟩
  · show Bv (vals (ctxOf u))
    simp only [Bv, vals]
    omega
  · have z := zf_clear_of_not4 nt
    rw [zf, beq_eq_false_iff_ne, ne_eq, sub_eq_zero_iff] at z
    have ne : rv (ctxOf s) .rax ≠ rv (ctxOf s) .rbx := fun eq => z (BitVec.eq_of_toNat_eq eq)
    show Bv (vals (ctxOf u)) ∧ 0x451080 ≤ rv (ctxOf u) .rax ∧
      rv (ctxOf u) .rax ≤ 0x451084 ∧ rv (ctxOf u) .rax % 4 = 0
    simp only [Bv, vals]
    omega

theorem s_9f3 : StepOk PG pipeTable 0x4039f3 :=
  regStep pipeTable 0x4039f3 0x4039f7 .pa .st .r13
    (fun v => (v .rax + 4) % 0x10000000000000000)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row4039f3 inv active step pc
      have v : (ctxOf u).get .r13 = (ctxOf s).get .rax + (0x4 : BitVec 8).signExtend 64 :=
        eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_addc v (by decide +kernel)⟩)
    (fun v v' e d g => by
      have := e .rax (by decide)
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r15 (by decide)
      have := e .r12 (by decide)
      simp only [PG, Bv, A] at g ⊢
      omega)

theorem s_a00 : StepOk PG pipeTable 0x403a00 :=
  regStep pipeTable 0x403a00 0x403a03 .head .bA13 .r13 (fun v => v .rax)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row403a00 inv active step pc
      have v : (ctxOf u).get .r13 = (ctxOf s).get .rax := eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_of v⟩)
    (fun v v' e d g => by
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r15 (by decide)
      have := e .r12 (by decide)
      simp only [PG, Bv, A] at g ⊢
      omega)

/-- `cmp $0x18,%r15` at `0x403a03` and `0x403a49`: `ZF` clear gives `r15 ≠ 0x18`. -/
theorem r15_ne {s u : KernelState} {k : Kept .rdi s u}
    (zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .r15 - (0x18 : BitVec 8).signExtend 64 == 0))
    (clear : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false) (g : PG .bA13 (vals (ctxOf s))) :
    PG .ne (vals (ctxOf u)) := by
  have ne := ne_of_cmp8 (n := 0x18) zf clear (by decide +kernel)
  have g' := (keepMove .bA13 .rdi) _ _ (fun r ne => rv_keep k r ne) g
  have f' := rv_keep k .r15 (by decide)
  exact ⟨g'.1, g'.2, fun e => ne (f'.symm.trans e)⟩

theorem s_a03 : StepOk PG pipeTable 0x403a03 := by
  intro h s w i u es inv _ active step pc c
  have eff := fEff F4011a0P10.row403a03 inv active step pc
  have k : Kept .rdi s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .r15 - (0x18 : BitVec 8).signExtend 64 == 0) := eff.flags.2.2.2.1
  have g : PG .bA13 (vals (ctxOf s)) := sourceReg (tbl := pipeTable) (by decide) c
  exact land (next := 0x403a07) (.jcc 4 none (some .ne)) eff.rip (by decide)
    ⟨fun _ => trivial, fun nt => r15_ne (k := k) zf (zf_clear_of_not4 nt) g⟩

theorem s_a49 : StepOk PG pipeTable 0x403a49 := by
  intro h s w i u es inv _ active step pc c
  have eff := fEff F4011a0P10.row403a49 inv active step pc
  have k : Kept .rdi s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .r15 - (0x18 : BitVec 8).signExtend 64 == 0) := eff.flags.2.2.2.1
  have g : PG .bA13 (vals (ctxOf s)) := sourceReg (tbl := pipeTable) (by decide) c
  exact land (next := 0x403a4d) (.jcc 5 (some .ne) none) eff.rip (by decide)
    ⟨fun tk => r15_ne (k := k) zf ((taken5 _).mp tk) g, fun _ => trivial⟩

theorem s_a0d : StepOk PG pipeTable 0x403a0d :=
  regStep pipeTable 0x403a0d 0x403a11 .ne .ax .rax
    (fun v => (v .r14 + v .r15) % 0x10000000000000000)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row403a0d inv active step pc
      have v : (ctxOf u).get .rax = (ctxOf s).get .r14 + ((ctxOf s).get .r15 <<< 0) + 0 :=
        eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_lea v⟩)
    (fun v v' e d g => by
      have := e .r13 (by decide)
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r15 (by decide)
      have := e .r12 (by decide)
      simp only [PG, Bv, A] at g ⊢
      omega)

theorem s_a11 : StepOk PG pipeTable 0x403a11 :=
  regStep pipeTable 0x403a11 0x403a15 .ax .st .r15
    (fun v => (v .r15 + 4) % 0x10000000000000000)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row403a11 inv active step pc
      have v : (ctxOf u).get .r15 = (ctxOf s).get .r15 + (0x4 : BitVec 8).signExtend 64 :=
        eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_addc v (by decide +kernel)⟩)
    (fun v v' e d g => by
      have := e .rax (by decide)
      have := e .r13 (by decide)
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r12 (by decide)
      simp only [PG, Bv, A] at g ⊢
      omega)

theorem s_a20 : StepOk PG pipeTable 0x403a20 :=
  regStep pipeTable 0x403a20 0x403a23 .st .post .rax (fun v => v .r13)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row403a20 inv active step pc
      have v : (ctxOf u).get .rax = (ctxOf s).get .r13 := eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_of v⟩)
    (fun v v' e d g => by
      have := e .r13 (by decide)
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r15 (by decide)
      have := e .r12 (by decide)
      simp only [PG, Bv, A] at g ⊢
      omega)

/-- `test %rdi,%rdi` into the `js` back to the head: `rax = r13`. -/
theorem s_a23 : StepOk PG pipeTable 0x403a23 := by
  intro h s w i u es inv _ active step pc c
  have eff := fEff F4011a0P10.row403a23 inv active step pc
  have k : Kept .rdi s u := kept_of_effect eff rfl
  have g := (keepMove .post .rdi) _ _ (fun r ne => rv_keep k r ne)
    (sourceReg (tbl := pipeTable) (by decide) c)
  refine land (next := 0x403a26) (.jcc 8 (some .head) none) eff.rip (by decide)
    ⟨fun _ => ?_, fun _ => trivial⟩
  obtain ⟨b, a, eq⟩ := g
  refine ⟨b, ?_⟩
  show A (rv (ctxOf u) .rax)
  rw [show rv (ctxOf u) .rax = rv (ctxOf u) .r13 from eq]
  exact a

/-- `s_a2d` from the source facts. -/
theorem s_a2dS : StepOkS PG pipeTable 0x403a2d := by
  intro h s w i u es inv sf earlier active step pc _
  obtain ⟨h0, e0, rest, eq, sel0, at0, regs⟩ := close_regs_src inv sf active pc
  have c0 := clause_at (earlier eq) sel0
  rw [at0] at c0
  have g0 : PG .post (vals (ctxOf e0.before)) := sourceReg (tbl := pipeTable) (by decide) c0
  simp only [PG, Bv, A, vals] at g0
  have eff := fEff F4011a0P10.row403a2d inv active step pc
  have k : Kept .rax s u := kept_of_effect eff rfl
  have v : (ctxOf u).get .rax = (ctxOf s).get .r13 := eff.writes
  have ra := rv_of v
  have k12 := rv_keep k .r12 (by decide)
  have k13 := rv_keep k .r13 (by decide)
  have k14 := rv_keep k .r14 (by decide)
  have k15 := rv_keep k .r15 (by decide)
  have kb := rv_keep k .rbx (by decide)
  have s12 := regs .r12 (by simp [closeRow])
  have s13 := regs .r13 (by simp [closeRow])
  have s14 := regs .r14 (by simp [closeRow])
  have s15 := regs .r15 (by simp [closeRow])
  have sb := regs .rbx (by simp [closeRow])
  refine land (next := 0x403a30) (.reg .head) eff.rip (by decide) ?_
  show PG .head (vals (ctxOf u))
  simp only [PG, Bv, A, vals]
  omega

theorem s_a40 : StepOk PG pipeTable 0x403a40 := by
  intro h s w i u es inv _ active step pc c
  have eff := fEff F4011a0P10.row403a40 inv active step pc
  have k : Kept .rdi s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .r12 - (0x10 : BitVec 8).signExtend 64 == 0) := eff.flags.2.2.2.1
  have g := (keepMove .b .rdi) _ _ (fun r ne => rv_keep k r ne)
    (sourceReg (tbl := pipeTable) (by decide) c)
  refine land (next := 0x403a44) (.jcc 5 (some .r12ne) (some .b)) eff.rip (by decide)
    ⟨fun tk => ⟨g, ?_⟩, fun _ => g⟩
  have ne := ne_of_cmp8 (n := 0x10) zf ((taken5 _).mp tk) (by decide +kernel)
  have f' := rv_keep k .r12 (by decide)
  exact fun e => ne (f'.symm.trans e)

theorem s_a46 : StepOk PG pipeTable 0x403a46 :=
  regStep pipeTable 0x403a46 0x403a49 .b .bA13 .r13 (fun _ => 0)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row403a46 inv active step pc
      have v : (ctxOf u).get .r13 =
          (((ctxOf s).get .r13).setWidth 32 ^^^ ((ctxOf s).get .r13).setWidth 32).setWidth 64 :=
        eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_xor v⟩)
    (fun v v' e d g => by
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r15 (by decide)
      have := e .r12 (by decide)
      simp only [PG, Bv, A] at g ⊢
      omega)

theorem s_a54 : StepOk PG pipeTable 0x403a54 :=
  regStep pipeTable 0x403a54 0x403a58 .r12ne .ax12 .rax
    (fun v => (v .r14 + v .r12) % 0x10000000000000000)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row403a54 inv active step pc
      have v : (ctxOf u).get .rax = (ctxOf s).get .r14 + ((ctxOf s).get .r12 <<< 0) + 0 :=
        eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_lea v⟩)
    (fun v v' e d g => by
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r15 (by decide)
      have := e .r12 (by decide)
      simp only [PG, Bv] at g ⊢
      omega)

theorem s_a58 : StepOk PG pipeTable 0x403a58 :=
  regStep pipeTable 0x403a58 0x403a5c .ax12 .ax12b .r12
    (fun v => (v .r12 + 4) % 0x10000000000000000)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row403a58 inv active step pc
      have v : (ctxOf u).get .r12 = (ctxOf s).get .r12 + (0x4 : BitVec 8).signExtend 64 :=
        eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_addc v (by decide +kernel)⟩)
    (fun v v' e d g => by
      have := e .rax (by decide)
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r15 (by decide)
      simp only [PG, Bv] at g ⊢
      omega)

theorem s_a5c : StepOk PG pipeTable 0x403a5c :=
  regStep pipeTable 0x403a5c 0x403a5f .ax12b .st .r13 (fun _ => 0)
    (fun {h s w i u es} inv active step pc => by
      have eff := fEff F4011a0P10.row403a5c inv active step pc
      have v : (ctxOf u).get .r13 =
          (((ctxOf s).get .r13).setWidth 32 ^^^ ((ctxOf s).get .r13).setWidth 32).setWidth 64 :=
        eff.writes
      exact ⟨eff.rip, kept_of_effect eff rfl, fun _ => rv_xor v⟩)
    (fun v v' e d g => by
      have := e .rax (by decide)
      have := e .r14 (by decide)
      have := e .rbx (by decide)
      have := e .r15 (by decide)
      have := e .r12 (by decide)
      simp only [PG, Bv, A] at g ⊢
      omega)

set_option maxHeartbeats 4000000 in
theorem pipeStepsS : ∀ a ∈ pipeSrc, StepOkS PG pipeTable a := by
  simp only [pipeSrc, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨s_994S, s_272S, StepOk.src (jccStep pipeTable (.jcc8 4 0x2e) 0x403997 4 (some .e0) none),
    s_9c7.src, s_9ce.src, s_9d4.src,
    StepOk.src (keepRow F4011a0P10.row4039da 0x4039da 0x4039dd .e3 .rbp), s_9dd.src, s_9e0.src,
    StepOk.src (jccStep pipeTable (.jcc8 4 0x1a) 0x4039e4 4 (some .head) (some .head)),
    StepOk.src (keepRow F4011a0P10.row4039e6 0x4039e6 0x4039e9 .head .rbp), s_9e9.src,
    StepOk.src (jccStep pipeTable (.jcc8 4 0x52) 0x4039ec 4 (some .b) (some .nz)), s_9ee.src,
    StepOk.src (jccStep pipeTable (.jcc8 4 0x4d) 0x4039f1 4 (some .b) (some .pa)), s_9f3.src,
    StepOk.src (jmpStep pipeTable (.jmp8 0x1e) 0x4039f7 .st), s_a00.src, s_a03.src,
    StepOk.src (jccStep pipeTable (.jcc32 4 0x1dd0) 0x403a07 4 none (some .ne)), s_a0d.src,
    s_a11.src, StepOk.src (keepRow F4011a0P10.row403a15 0x403a15 0x403a17 .st .rbp),
    StepOk.src (keepRow F4011a0P10.row403a17 0x403a17 0x403a1a .st .rdi),
    StepOk.src (keepRow F4011a0P10.row403a1a 0x403a1a 0x403a20 .st .rdi), s_a20.src, s_a23.src,
    StepOk.src (jccStep pipeTable (.jcc8 8 0xb8) 0x403a26 8 (some .head) none), s_a2dS,
    StepOk.src (jmpStep pipeTable (.jmp8 0xae) 0x403a30 .head), s_a40.src,
    StepOk.src (jccStep pipeTable (.jcc8 5 0x0e) 0x403a44 5 (some .r12ne) (some .b)), s_a46.src,
    s_a49.src, StepOk.src (jccStep pipeTable (.jcc8 5 0xbe) 0x403a4d 5 (some .ne) none), s_a54.src,
    s_a58.src, s_a5c.src, StepOk.src (jmpStep pipeTable (.jmp8 0xb6) 0x403a5f .st)⟩

/-! ### The checks of the table -/

set_option maxRecDepth 200000 in
theorem pipeSweep : All.allEntries.all (intoOk pipeSrc (pipeTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem pipeCalls : successors.all (callBack pipeSrc (pipeTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem pipeOk : tableOk pipeTable = true := by decide +kernel

/-- The walk's invariant from the source facts. -/
theorem pipeInvS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) :
    Inv PG pipeTable s :=
  inv_ofS pipeTable pipeSrc pipeStepsS pipeSweep pipeCalls pipeOk inv sf

end Pipe
end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
