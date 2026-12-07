import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecodedProvenance
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.RunLayout

/-! # `Dec::tstr`'s UTF-8 loop loads

After the bounds checks, `Dec::tstr` validates the slice `[rcx, rcx + rax)` (`rcx = buf + pos`,
`rax = n`) with the inlined `core::str::from_utf8` loop. Its ten loads are guarded by a register
clause walk over the loop (`0x4060da`–`0x406286`), entered from the decoder walk's clause `.base`
at `0x4060d6` (`DecProv.src_inv`):
* `G`: the slice is in the request buffer (`InRequest rcx rax`), `rdi = rcx + 8` and
  `rdx ≤ rax - 15` (the ASCII block end), kept through the loop;
* the byte loads `[rcx + i]` (`0x406120`, `0x406160`, `0x4061b3`, `0x4061e2`, `0x406242`,
  `0x406264`, `0x406274`): `i < rax`, from the `cmp`/`jae` (or `jb`) before each;
* the block loads `[rdi + r8]`, `[rdi + r8 - 8]` (`0x406149`, `0x40614d`): `r8 < rdx`;
* the width table `0x40714f(%r10)` (`0x406180`): `r10` a zero-extended byte, in the read-only data.
The guards are `guard_406120` … `guard_406274`, from the walk's clause at a `RunAfter` successor. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
namespace TstrLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Sub.Kept WriteCensus
open DecProv (rv cf zf ctxOf rv_ctxOf get_ctxOf cf_ctxOf zf_ctxOf mem_of_lookup bv_of keeps
  reg_of_gpr jcc_core cmp_cf cmp_zf c2f c3f c4f c5f InRequest)

/-! ## Clauses -/

/-- The loop invariant: the slice in the request buffer, `rdi = rcx + 8`, `rdx ≤ rax - 15`. -/
def G (c : ThreadContext) : Prop :=
  InRequest (rv c .rcx) (rv c .rax) ∧ rv c .rdi = rv c .rcx + 8 ∧ rv c .rdx ≤ rv c .rax - 15

/-- Before the loop: the slice and `rcx = r8 + rdi`. -/
def P0 (c : ThreadContext) : Prop :=
  InRequest (rv c .rcx) (rv c .rax) ∧ rv c .rcx = rv c .r8 + rv c .rdi

inductive LCl
  | pre0 | pre1 | pre2 | pre3 | pre4 | pre5 | pre6 | pre7 | pre8
  | g
  | idx (r : X86.Syntax.Reg)
  | byte
  | cfLt (r q : X86.Syntax.Reg)
  | blk
  | le8
  | zfLe
  deriving DecidableEq

def LCl.Fact : LCl → ThreadContext → Prop
  | .pre0, c => P0 c
  | .pre1, c => P0 c ∧ rv c .rdx = 0
  | .pre2, c => P0 c ∧ rv c .rdx = 0 ∧ rv c .rsi = rv c .rax
  | .pre3, c => P0 c ∧ rv c .rdx = 0 ∧ (cf c = false → rv c .rsi + 15 = rv c .rax)
  | .pre4, c => P0 c ∧ rv c .rdx ≤ rv c .rax - 15
  | .pre5, c => P0 c ∧ rv c .rdx ≤ rv c .rax - 15 ∧ (zf c = false → rv c .rax ≠ 0)
  | .pre6, c => P0 c ∧ rv c .rdx ≤ rv c .rax - 15 ∧ rv c .rax ≠ 0
  | .pre7, c => InRequest (rv c .rcx) (rv c .rax) ∧ rv c .rdi = rv c .rcx ∧
      rv c .rdx ≤ rv c .rax - 15 ∧ rv c .rax ≠ 0
  | .pre8, c => G c ∧ rv c .rax ≠ 0
  | .g, c => G c
  | .idx r, c => G c ∧ rv c r < rv c .rax
  | .byte, c => G c ∧ rv c .r10 < 256
  | .cfLt r q, c => G c ∧ (cf c = true → rv c r < rv c q)
  | .blk, c => G c ∧ rv c .r8 < rv c .rdx
  | .le8, c => G c ∧ rv c .r8 ≤ rv c .rax
  | .zfLe, c => G c ∧ rv c .r8 ≤ rv c .rax ∧ (zf c = false → rv c .rax ≠ rv c .r8)

/-- The registers of `G`. -/
def gRegs : List X86.Syntax.Reg := [.rcx, .rax, .rdi, .rdx]

/-- The registers a register-only clause reads. -/
def LCl.regs : LCl → List X86.Syntax.Reg
  | .pre0 => [.rcx, .rax, .r8, .rdi]
  | .pre1 => [.rcx, .rax, .r8, .rdi, .rdx]
  | .pre2 => [.rcx, .rax, .r8, .rdi, .rdx, .rsi]
  | .pre4 | .pre6 => [.rcx, .rax, .r8, .rdi, .rdx]
  | .pre7 | .pre8 | .g => gRegs
  | .idx r => r :: gRegs
  | .byte => .r10 :: gRegs
  | .blk | .le8 => .r8 :: gRegs
  | _ => []

/-- The register-only clauses. -/
def LCl.plain : LCl → Bool
  | .pre3 | .pre5 | .cfLt _ _ | .zfLe => false
  | _ => true

/-- The clauses that include `G`. -/
def LCl.hasG : LCl → Bool
  | .pre0 | .pre1 | .pre2 | .pre3 | .pre4 | .pre5 | .pre6 | .pre7 => false
  | _ => true

/-- `b` follows from `a`: equal, or `b = G` and `a` includes it. -/
def lweaker (a b : LCl) : Bool := a == b || (b == .g && a.hasG)

theorem LCl.toG {cl : LCl} (hg : cl.hasG = true) {c : ThreadContext} (f : cl.Fact c) : G c := by
  cases cl <;> simp only [LCl.hasG, Bool.false_eq_true] at hg <;> first | exact f.1 | exact f

theorem LCl.weaken {a b : LCl} (w : lweaker a b = true) {c : ThreadContext} (f : a.Fact c) :
    b.Fact c := by
  unfold lweaker at w
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at w
  rcases w with rfl | ⟨rfl, hg⟩
  · exact f
  · exact LCl.toG hg f

theorem LCl.congr {cl : LCl} (p : cl.plain = true) {c c' : ThreadContext}
    (same : ∀ r ∈ cl.regs, c'.get r = c.get r) (f : cl.Fact c) : cl.Fact c' := by
  have hr : ∀ r ∈ cl.regs, rv c' r = rv c r := fun r m => by unfold rv; rw [same r m]
  cases cl <;> simp only [LCl.plain, Bool.false_eq_true] at p <;>
    simp only [LCl.regs, gRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hr <;>
    simp only [LCl.Fact, G, P0, hr] <;> exact f

theorem c2t (f : StatusFlags) (h : condHolds 2 f = true) : f.CF = true := by
  rw [show condHolds 2 f = f.CF by cases f; rfl] at h; exact h

theorem c5t (f : StatusFlags) (h : condHolds 5 f = true) : f.ZF = false := by
  rw [show condHolds 5 f = !f.ZF by cases f; rfl] at h; simpa using h

/-- The walk's clauses. -/
def ltable : List (Nat × LCl) := [
  (0x4060da, .pre0), (0x4060de, .pre0), (0x4060e0, .pre1), (0x4060e3, .pre2),
  (0x4060e7, .pre3), (0x4060eb, .pre4), (0x4060ee, .pre5), (0x4060f4, .pre6),
  (0x4060f8, .pre6), (0x4060fc, .pre6), (0x406100, .pre6), (0x406103, .pre6),
  (0x406106, .pre7), (0x40610a, .pre8), (0x40610d, .idx .r8), (0x406117, .idx .r8),
  (0x406120, .idx .r8), (0x406125, .byte), (0x406128, .byte), (0x40612a, .g),
  (0x40612d, .g), (0x406130, .g), (0x406134, .g), (0x40613a, .g),
  (0x406140, .g), (0x406144, .g), (0x406147, .cfLt .r8 .rdx), (0x406149, .blk),
  (0x40614d, .blk), (0x406152, .g), (0x406155, .g), (0x406157, .g),
  (0x40615a, .cfLt .r8 .rax), (0x406160, .idx .r8), (0x406165, .idx .r8), (0x40616b, .idx .r8),
  (0x40616e, .le8), (0x406171, .zfLe), (0x406180, .byte), (0x406188, .g),
  (0x40618c, .g), (0x40618e, .g), (0x406192, .g), (0x406194, .g),
  (0x406198, .g), (0x40619e, .g), (0x4061a1, .g), (0x4061a6, .g),
  (0x4061aa, .g), (0x4061ad, .cfLt .r11 .rax), (0x4061b3, .idx .r11), (0x4061b8, .g),
  (0x4061bf, .g), (0x4061c1, .g), (0x4061c8, .g), (0x4061ca, .g),
  (0x4061ce, .g), (0x4061d5, .g), (0x4061d9, .g), (0x4061dc, .cfLt .r11 .rax),
  (0x4061e2, .idx .r11), (0x4061e7, .g), (0x4061ee, .g), (0x4061f0, .g),
  (0x4061f7, .g), (0x4061f9, .g), (0x4061fd, .g), (0x406204, .g),
  (0x406208, .g), (0x40620c, .g), (0x406213, .g), (0x406217, .g),
  (0x40621b, .g), (0x40621f, .g), (0x406223, .g), (0x406227, .g),
  (0x406229, .g), (0x40622d, .g), (0x406231, .g), (0x406233, .g),
  (0x406237, .g), (0x406239, .g), (0x40623d, .g), (0x406240, .cfLt .r8 .rax),
  (0x406242, .idx .r8), (0x406247, .g), (0x40624b, .g), (0x40624f, .g),
  (0x406253, .g), (0x406255, .g), (0x406259, .g), (0x40625b, .g),
  (0x40625f, .g), (0x406262, .cfLt .r10 .rax), (0x406264, .idx .r10), (0x406269, .g),
  (0x40626b, .g), (0x40626f, .g), (0x406272, .cfLt .r8 .rax), (0x406274, .idx .r8),
  (0x406279, .g), (0x40627b, .g), (0x406280, .g), (0x406283, .g),
  (0x406286, .cfLt .r8 .rax)]

def lzone : List Nat := [
  0x4060da, 0x4060de, 0x4060e0, 0x4060e3, 0x4060e7, 0x4060eb, 0x4060ee, 0x4060f4, 0x4060f8,
  0x4060fc, 0x406100, 0x406103, 0x406106, 0x40610a, 0x40610d, 0x406117, 0x406120, 0x406125,
  0x406128, 0x40612a, 0x40612d, 0x406130, 0x406134, 0x40613a, 0x406140, 0x406144, 0x406147,
  0x406149, 0x40614d, 0x406152, 0x406155, 0x406157, 0x40615a, 0x406160, 0x406165, 0x40616b,
  0x40616e, 0x406171, 0x406180, 0x406188, 0x40618c, 0x40618e, 0x406192, 0x406194, 0x406198,
  0x40619e, 0x4061a1, 0x4061a6, 0x4061aa, 0x4061ad, 0x4061b3, 0x4061b8, 0x4061bf, 0x4061c1,
  0x4061c8, 0x4061ca, 0x4061ce, 0x4061d5, 0x4061d9, 0x4061dc, 0x4061e2, 0x4061e7, 0x4061ee,
  0x4061f0, 0x4061f7, 0x4061f9, 0x4061fd, 0x406204, 0x406208, 0x40620c, 0x406213, 0x406217,
  0x40621b, 0x40621f, 0x406223, 0x406227, 0x406229, 0x40622d, 0x406231, 0x406233, 0x406237,
  0x406239, 0x40623d, 0x406240, 0x406242, 0x406247, 0x40624b, 0x40624f, 0x406253, 0x406255,
  0x406259, 0x40625b, 0x40625f, 0x406262, 0x406264, 0x406269, 0x40626b, 0x40626f, 0x406272,
  0x406274, 0x406279, 0x40627b, 0x406280, 0x406283, 0x406286]

/-- The one successor of each source that is not a jump. -/
def lnexts : List (Nat × Nat) := [
  (0x4060d6, 0x4060da), (0x4060da, 0x4060de), (0x4060de, 0x4060e0), (0x4060e0, 0x4060e3), (0x4060e3, 0x4060e7),
  (0x4060e7, 0x4060eb), (0x4060eb, 0x4060ee), (0x4060f4, 0x4060f8), (0x4060f8, 0x4060fc), (0x4060fc, 0x406100),
  (0x406100, 0x406103), (0x406103, 0x406106), (0x406106, 0x40610a), (0x40610a, 0x40610d), (0x40610d, 0x406117),
  (0x406117, 0x406120), (0x406120, 0x406125), (0x406125, 0x406128), (0x40612a, 0x40612d), (0x40612d, 0x406130),
  (0x406130, 0x406134), (0x406140, 0x406144), (0x406144, 0x406147), (0x406149, 0x40614d), (0x40614d, 0x406152),
  (0x406152, 0x406155), (0x406157, 0x40615a), (0x406160, 0x406165), (0x40616b, 0x40616e), (0x40616e, 0x406171),
  (0x406180, 0x406188), (0x406188, 0x40618c), (0x40618e, 0x406192), (0x406194, 0x406198), (0x40619e, 0x4061a1),
  (0x4061a6, 0x4061aa), (0x4061aa, 0x4061ad), (0x4061b3, 0x4061b8), (0x4061b8, 0x4061bf), (0x4061c1, 0x4061c8),
  (0x4061ca, 0x4061ce), (0x4061d5, 0x4061d9), (0x4061d9, 0x4061dc), (0x4061e2, 0x4061e7), (0x4061e7, 0x4061ee),
  (0x4061f0, 0x4061f7), (0x4061f9, 0x4061fd), (0x406204, 0x406208), (0x406208, 0x40620c), (0x406213, 0x406217),
  (0x406217, 0x40621b), (0x40621f, 0x406223), (0x406223, 0x406227), (0x406229, 0x40622d), (0x40622d, 0x406231),
  (0x406233, 0x406237), (0x406239, 0x40623d), (0x40623d, 0x406240), (0x406242, 0x406247), (0x40624b, 0x40624f),
  (0x40624f, 0x406253), (0x406255, 0x406259), (0x40625b, 0x40625f), (0x40625f, 0x406262), (0x406264, 0x406269),
  (0x40626b, 0x40626f), (0x40626f, 0x406272), (0x406274, 0x406279), (0x40627b, 0x406280), (0x406280, 0x406283),
  (0x406283, 0x406286)]

theorem lzone_eq : ltable.map Prod.fst = lzone := by decide

def LClause (pc : Nat) (ctx : ThreadContext) : Prop :=
  match ltable.lookup pc with
  | none => True
  | some cl => cl.Fact ctx

def LSrcInv (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → LClause ctx.RIP.toNat ctx

/-- One step from the source `a` keeps the clauses. -/
def LStepOk (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
    LClause a (ctxOf s) → LClause u.RIP.toNat (ctxOf u)

theorem lsource {ctx : ThreadContext} {a : Nat} {cl : LCl} (look : ltable.lookup a = some cl)
    (c : LClause a ctx) : cl.Fact ctx := by
  unfold LClause at c
  rw [look] at c
  exact c

theorem lland {u : KernelState} {n : Nat} {cl : LCl} (rip : u.RIP.toNat = n)
    (look : ltable.lookup n = some cl) (fact : cl.Fact (ctxOf u)) :
    LClause u.RIP.toNat (ctxOf u) := by
  unfold LClause
  rw [rip, look]
  exact fact

theorem lnoneC {n : Nat} (look : ltable.lookup n = none) (c : ThreadContext) : LClause n c := by
  unfold LClause
  rw [look]
  trivial

theorem lsomeC {n : Nat} {cl : LCl} (look : ltable.lookup n = some cl) {c : ThreadContext}
    (fact : cl.Fact c) : LClause n c := by
  unfold LClause
  rw [look]
  exact fact

/-! ## Successors -/

def lnextOK (p : BitVec 64 × StepKind) : Bool :=
  match lnexts.lookup p.1.toNat with
  | none => true
  | some n => DecProv.succIs n p.2

set_option maxRecDepth 65536 in
theorem lnexts_ok : Census.All.allEntries.all lnextOK = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem lnexts_reached : lnexts.all (fun p => ReleasePC.reached p.1) = true := by decide +kernel

theorem lnext_of {a n : Nat} (look : lnexts.lookup a = some n) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP.toNat = a)
    (step : Engine.step P s (.run i) = .next u es) : u.RIP.toNat = n := by
  have reach : ReleasePC.reached s.RIP.toNat = true := by
    have m : (a, n) ∈ lnexts := mem_of_lookup look
    have r : ReleasePC.reached (a, n).1 = true := List.all_eq_true.mp lnexts_reached _ m
    rw [pc]
    exact r
  obtain ⟨kind, kmem, specFn⟩ := All.stepSpec_of_reached reach
  have spec := specFn inv active rfl step
  have c := List.all_eq_true.mp lnexts_ok _ kmem
  simp only [lnextOK, pc, look] at c
  cases kind with
  | sys => simp [DecProv.succIs] at c
  | ord se np =>
    obtain ⟨_, _, next⟩ := spec
    cases np with
    | fall x => simp only [DecProv.succIs, beq_iff_eq] at c; rw [next.1]; exact c
    | _ => simp [DecProv.succIs] at c

/-- A step into a clause established by the step itself. -/
theorem lvalS {a n : Nat} {cl' : LCl} (nx : lnexts.lookup a = some n := by decide)
    (lookN : ltable.lookup n = some cl' := by decide)
    (move : ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
      LClause a (ctxOf s) → cl'.Fact (ctxOf u)) : LStepOk a :=
  fun inv sf active step pc c =>
    lland (lnext_of nx inv active pc step) lookN (move inv sf active step pc c)

theorem kept {a : Nat} {r : X86.Syntax.Reg} (k : keeps a r = true) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP.toNat = a)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue r = s.regValue r :=
  DecProv.kept k inv active pc step

/-- The registers `regs` are kept by the step at `a`. -/
theorem keptAll {a : Nat} {regs : List X86.Syntax.Reg} (k : regs.all (keeps a) = true)
    {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP.toNat = a) (step : Engine.step P s (.run i) = .next u es) :
    ∀ r ∈ regs, (ctxOf u).get r = (ctxOf s).get r := fun r m => by
  rw [get_ctxOf, get_ctxOf]
  exact kept (List.all_eq_true.mp k r m) inv active pc step

/-- `G` across a step that keeps its registers. -/
theorem G_kept {a : Nat} (k : gRegs.all (keeps a) = true) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP.toNat = a)
    (step : Engine.step P s (.run i) = .next u es) (g : G (ctxOf s)) : G (ctxOf u) :=
  LCl.congr (cl := .g) rfl (keptAll k inv active pc step) g

/-- The clause at `n` follows from the one at `a` and reads registers `a` keeps. -/
def keepOK (a n : Nat) : Bool :=
  match ltable.lookup a, ltable.lookup n with
  | some cl, some cl' => lweaker cl cl' && cl'.plain && cl'.regs.all (keeps a)
  | _, none => true
  | none, some _ => false

theorem keepS (a n : Nat) (ok : keepOK a n = true := by decide +kernel)
    (nx : lnexts.lookup a = some n := by decide) : LStepOk a := by
  intro h s w i u es inv _ active step pc c
  have rip := lnext_of nx inv active pc step
  cases ln : ltable.lookup n with
  | none => rw [rip]; exact lnoneC ln _
  | some cl' =>
    cases la : ltable.lookup a with
    | none => simp [keepOK, la, ln] at ok
    | some cl =>
      simp only [keepOK, la, ln, Bool.and_eq_true] at ok
      obtain ⟨⟨w, plain⟩, regs⟩ := ok
      exact lland rip ln (LCl.congr plain (keptAll regs inv active pc step)
        (LCl.weaken w (lsource la c)))

/-- A census step at `a` into the clause `cl'`, from its effect. -/
theorem lgateS (row : GateEffectSite) {a n : Nat} {cl' : LCl}
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl) (nx : lnexts.lookup a = some n := by decide)
    (lookN : ltable.lookup n = some cl' := by decide) (lt : a < 2 ^ 64 := by decide)
    (move : ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
      LClause a (ctxOf s) → (row.effect (attemptState s i.bits)).Holds s u →
      cl'.Fact (ctxOf u)) : LStepOk a :=
  lvalS nx lookN fun inv sf active step pc c =>
    move inv sf active step pc c
      (PhaseSrc.effectAt row inv active step ((bv_of pc lt).trans pcEq.symm))

/-! ## Jumps -/

/-- A jump edge from `a` to `t` under the branch condition `cc = b`. -/
def LEdge (a t : Nat) (cc : BitVec 4) (b : Bool) : Prop :=
  ∀ c c' : ThreadContext, LClause a c → condHolds cc (StatusFlags.ofRFLAGS c.RFLAGS) = b →
    (∀ r, c'.get r = c.get r) → LClause t c'

/-- The clause at `t` follows from the one at `a` (or `t` has none). -/
def edgeOK (a t : Nat) : Bool :=
  match ltable.lookup a, ltable.lookup t with
  | _, none => true
  | some cl, some cl' => lweaker cl cl' && cl'.plain
  | none, some _ => false

theorem wE0 {a t : Nat} (ok : edgeOK a t = true) :
    ∀ c c' : ThreadContext, LClause a c → (∀ r, c'.get r = c.get r) → LClause t c' := by
  intro c c' cl same
  cases lt : ltable.lookup t with
  | none => exact lnoneC lt _
  | some cl' =>
    cases la : ltable.lookup a with
    | none => simp [edgeOK, la, lt] at ok
    | some cl0 =>
      simp only [edgeOK, la, lt, Bool.and_eq_true] at ok
      exact lsomeC lt (LCl.congr ok.2 (fun r _ => same r) (LCl.weaken ok.1 (lsource la cl)))

theorem wE {a t : Nat} {cc : BitVec 4} {b : Bool} (ok : edgeOK a t = true := by decide) :
    LEdge a t cc b :=
  fun c c' cl _ same => wE0 ok c c' cl same

/-- An edge whose clause at `t` uses the branch condition. -/
theorem iE {a t : Nat} {cc : BitVec 4} {b : Bool} (cl cl' : LCl)
    (la : ltable.lookup a = some cl := by decide) (lt : ltable.lookup t = some cl' := by decide)
    (plain : cl'.plain = true := by decide)
    (imp : ∀ c, cl.Fact c → condHolds cc (StatusFlags.ofRFLAGS c.RFLAGS) = b → cl'.Fact c) :
    LEdge a t cc b :=
  fun c _ c0 cond same => lsomeC lt (LCl.congr plain (fun r _ => same r) (imp c (lsource la c0) cond))

theorem ljccS {a t n : Nat} {cc : BitVec 4}
    (move : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = a →
      Engine.step P s (.run i) = .next u es → u.GPR = s.GPR ∧
        u.RIP.toNat = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then t else n)
    (onT : LEdge a t cc true) (onF : LEdge a n cc false) : LStepOk a := by
  intro h s w i u es inv _ active step pc c
  obtain ⟨gpr, rip⟩ := move inv active pc step
  have same : ∀ r, (ctxOf u).get r = (ctxOf s).get r := by
    intro r
    rw [get_ctxOf, get_ctxOf]
    exact reg_of_gpr gpr r
  cases cond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
  | true =>
    rw [cond] at rip
    simp only [ite_true] at rip
    rw [rip]
    exact onT _ _ c cond same
  | false =>
    rw [cond] at rip
    simp only [Bool.false_eq_true, ite_false] at rip
    rw [rip]
    exact onF _ _ c cond same

/-- A `jcc rel8` at `a`. -/
theorem ljcc8S {a t n : Nat} (cc : BitVec 4) (d : BitVec 8)
    (checked : (JumpForm.jcc8 cc d).check (BitVec.ofNat 64 a) = true := by decide +kernel)
    (tgt : ((JumpForm.jcc8 cc d).target (BitVec.ofNat 64 a)).toNat = t := by decide +kernel)
    (fall : (BitVec.add (BitVec.ofNat 64 a) (BitVec.ofNat 64 2)).toNat = n := by decide +kernel)
    (text : 0x400000 ≤ a ∧ a < 0x407000 := by decide)
    (onT : LEdge a t cc true := by exact wE) (onF : LEdge a n cc false := by exact wE) :
    LStepOk a :=
  ljccS (fun {_ s _ _ u _} inv active pc step => by
    have ip : s.RIP = BitVec.ofNat 64 a := bv_of pc (by omega)
    obtain ⟨_, _, gpr, rip⟩ := JumpForm.step_exact (.jcc8 cc d) inv.endpoint.refined.machine active
      (by rw [pc]; exact text.1) (by rw [pc]; exact text.2) (by rw [ip]; exact checked) step
    have rip' : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
        then (JumpForm.jcc8 cc d).target s.RIP else BitVec.add s.RIP (BitVec.ofNat 64 2) := rip
    exact ⟨gpr, jcc_core (T := fun x => (JumpForm.jcc8 cc d).target x) ip rip' tgt fall⟩) onT onF

/-- A `jcc rel32` at `a`. -/
theorem ljcc32S {a t n : Nat} (cc : BitVec 4) (d : BitVec 32)
    (checked : (JumpForm.jcc32 cc d).check (BitVec.ofNat 64 a) = true := by decide +kernel)
    (tgt : ((JumpForm.jcc32 cc d).target (BitVec.ofNat 64 a)).toNat = t := by decide +kernel)
    (fall : (BitVec.add (BitVec.ofNat 64 a) (BitVec.ofNat 64 6)).toNat = n := by decide +kernel)
    (text : 0x400000 ≤ a ∧ a < 0x407000 := by decide)
    (onT : LEdge a t cc true := by exact wE) (onF : LEdge a n cc false := by exact wE) :
    LStepOk a :=
  ljccS (fun {_ s _ _ u _} inv active pc step => by
    have ip : s.RIP = BitVec.ofNat 64 a := bv_of pc (by omega)
    obtain ⟨_, _, gpr, rip⟩ := JumpForm.step_exact (.jcc32 cc d) inv.endpoint.refined.machine
      active (by rw [pc]; exact text.1) (by rw [pc]; exact text.2) (by rw [ip]; exact checked) step
    have rip' : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
        then (JumpForm.jcc32 cc d).target s.RIP else BitVec.add s.RIP (BitVec.ofNat 64 6) := rip
    exact ⟨gpr, jcc_core (T := fun x => (JumpForm.jcc32 cc d).target x) ip rip' tgt fall⟩) onT onF

/-- An unconditional `jmp` at `a` to `t`. -/
theorem ljmpS {a t : Nat} (f : JumpForm)
    (checked : f.check (BitVec.ofNat 64 a) = true := by decide +kernel)
    (tgt : (f.target (BitVec.ofNat 64 a)).toNat = t := by decide +kernel)
    (isJmp : (match f with | .jmp8 _ | .jmp32 _ => true | _ => false) = true := by decide)
    (text : 0x400000 ≤ a ∧ a < 0x407000 := by decide)
    (ok : edgeOK a t = true := by decide) : LStepOk a := by
  intro h s w i u es inv _ active step pc c
  have ip : s.RIP = BitVec.ofNat 64 a := bv_of pc (by omega)
  obtain ⟨_, _, gpr, rip⟩ := JumpForm.step_exact f inv.endpoint.refined.machine active
    (by rw [pc]; exact text.1) (by rw [pc]; exact text.2) (by rw [ip]; exact checked) step
  have rip' : u.RIP = f.target s.RIP := by
    cases f with
    | jmp8 _ => exact rip
    | jmp32 _ => exact rip
    | jcc8 _ _ => simp at isJmp
    | jcc32 _ _ => simp at isJmp
  have at_ : u.RIP.toNat = t := by rw [rip', ip]; exact tgt
  rw [at_]
  exact wE0 ok _ _ c fun r => by rw [get_ctxOf, get_ctxOf]; exact reg_of_gpr gpr r

/-! ## Steps that keep the clause, and jumps -/

theorem t_4060da : LStepOk 0x4060da := keepS 0x4060da 0x4060de
theorem t_4060ee : LStepOk 0x4060ee := ljcc32S (t := 0x40628c) (n := 0x4060f4) 4 0x198
    (onF := iE (.pre5) (.pre6) (imp := fun _ f cond => ⟨f.1, f.2.1, f.2.2 (c4f _ cond)⟩))
theorem t_4060f4 : LStepOk 0x4060f4 := keepS 0x4060f4 0x4060f8
theorem t_4060f8 : LStepOk 0x4060f8 := keepS 0x4060f8 0x4060fc
theorem t_4060fc : LStepOk 0x4060fc := keepS 0x4060fc 0x406100
theorem t_406100 : LStepOk 0x406100 := keepS 0x406100 0x406103
theorem t_40610d : LStepOk 0x40610d := keepS 0x40610d 0x406117
theorem t_406117 : LStepOk 0x406117 := keepS 0x406117 0x406120
theorem t_406125 : LStepOk 0x406125 := keepS 0x406125 0x406128
theorem t_406128 : LStepOk 0x406128 := ljcc8S (t := 0x406180) (n := 0x40612a) 8 0x56
theorem t_40612a : LStepOk 0x40612a := keepS 0x40612a 0x40612d
theorem t_40612d : LStepOk 0x40612d := keepS 0x40612d 0x406130
theorem t_406130 : LStepOk 0x406130 := keepS 0x406130 0x406134
theorem t_406134 : LStepOk 0x406134 := ljcc32S (t := 0x406280) (n := 0x40613a) 5 0x146
theorem t_40613a : LStepOk 0x40613a := ljmpS (t := 0x406144) (.jmp8 0x8)
theorem t_406140 : LStepOk 0x406140 := keepS 0x406140 0x406144
theorem t_406147 : LStepOk 0x406147 := ljcc8S (t := 0x406157) (n := 0x406149) 3 0xe
    (onF := iE (.cfLt .r8 .rdx) (.blk) (imp := fun _ f cond => ⟨f.1, f.2 (c3f _ cond)⟩))
theorem t_406149 : LStepOk 0x406149 := keepS 0x406149 0x40614d
theorem t_40614d : LStepOk 0x40614d := keepS 0x40614d 0x406152
theorem t_406152 : LStepOk 0x406152 := keepS 0x406152 0x406155
theorem t_406155 : LStepOk 0x406155 := ljcc8S (t := 0x406140) (n := 0x406157) 4 0xe9
theorem t_40615a : LStepOk 0x40615a := ljcc32S (t := 0x406283) (n := 0x406160) 3 0x123
    (onF := iE (.cfLt .r8 .rax) (.idx .r8) (imp := fun _ f cond => ⟨f.1, f.2 (c3f _ cond)⟩))
theorem t_406160 : LStepOk 0x406160 := keepS 0x406160 0x406165
theorem t_406165 : LStepOk 0x406165 := ljcc32S (t := 0x406283) (n := 0x40616b) 8 0x118
theorem t_406171 : LStepOk 0x406171 := ljcc8S (t := 0x406160) (n := 0x406173) 5 0xed
    (onT := iE (.zfLe) (.idx .r8) (imp := fun _ f cond => ⟨f.1, by have := f.2.2 (c5t _ cond); have := f.2.1; omega⟩))
theorem t_406180 : LStepOk 0x406180 := keepS 0x406180 0x406188
theorem t_406188 : LStepOk 0x406188 := keepS 0x406188 0x40618c
theorem t_40618c : LStepOk 0x40618c := ljcc8S (t := 0x4061d5) (n := 0x40618e) 4 0x47
theorem t_40618e : LStepOk 0x40618e := keepS 0x40618e 0x406192
theorem t_406192 : LStepOk 0x406192 := ljcc8S (t := 0x4061a6) (n := 0x406194) 4 0x12
theorem t_406194 : LStepOk 0x406194 := keepS 0x406194 0x406198
theorem t_406198 : LStepOk 0x406198 := ljcc32S (t := 0x406295) (n := 0x40619e) 5 0xf7
theorem t_40619e : LStepOk 0x40619e := keepS 0x40619e 0x4061a1
theorem t_4061a1 : LStepOk 0x4061a1 := ljmpS (t := 0x40623d) (.jmp32 0x97)
theorem t_4061a6 : LStepOk 0x4061a6 := keepS 0x4061a6 0x4061aa
theorem t_4061ad : LStepOk 0x4061ad := ljcc32S (t := 0x406295) (n := 0x4061b3) 3 0xe2
    (onF := iE (.cfLt .r11 .rax) (.idx .r11) (imp := fun _ f cond => ⟨f.1, f.2 (c3f _ cond)⟩))
theorem t_4061b3 : LStepOk 0x4061b3 := keepS 0x4061b3 0x4061b8
theorem t_4061b8 : LStepOk 0x4061b8 := keepS 0x4061b8 0x4061bf
theorem t_4061bf : LStepOk 0x4061bf := ljcc8S (t := 0x406204) (n := 0x4061c1) 4 0x43
theorem t_4061c1 : LStepOk 0x4061c1 := keepS 0x4061c1 0x4061c8
theorem t_4061c8 : LStepOk 0x4061c8 := ljcc8S (t := 0x40621f) (n := 0x4061ca) 5 0x55
theorem t_4061ca : LStepOk 0x4061ca := keepS 0x4061ca 0x4061ce
theorem t_4061ce : LStepOk 0x4061ce := ljcc8S (t := 0x406239) (n := 0x4061d0) 14 0x69
theorem t_4061d5 : LStepOk 0x4061d5 := keepS 0x4061d5 0x4061d9
theorem t_4061dc : LStepOk 0x4061dc := ljcc32S (t := 0x406295) (n := 0x4061e2) 3 0xb3
    (onF := iE (.cfLt .r11 .rax) (.idx .r11) (imp := fun _ f cond => ⟨f.1, f.2 (c3f _ cond)⟩))
theorem t_4061e2 : LStepOk 0x4061e2 := keepS 0x4061e2 0x4061e7
theorem t_4061e7 : LStepOk 0x4061e7 := keepS 0x4061e7 0x4061ee
theorem t_4061ee : LStepOk 0x4061ee := ljcc8S (t := 0x406213) (n := 0x4061f0) 4 0x23
theorem t_4061f0 : LStepOk 0x4061f0 := keepS 0x4061f0 0x4061f7
theorem t_4061f7 : LStepOk 0x4061f7 := ljcc8S (t := 0x40624b) (n := 0x4061f9) 5 0x52
theorem t_4061f9 : LStepOk 0x4061f9 := keepS 0x4061f9 0x4061fd
theorem t_4061fd : LStepOk 0x4061fd := ljcc8S (t := 0x40625b) (n := 0x4061ff) 14 0x5c
theorem t_406204 : LStepOk 0x406204 := keepS 0x406204 0x406208
theorem t_406208 : LStepOk 0x406208 := keepS 0x406208 0x40620c
theorem t_40620c : LStepOk 0x40620c := ljcc8S (t := 0x406239) (n := 0x40620e) 4 0x2b
theorem t_406213 : LStepOk 0x406213 := keepS 0x406213 0x406217
theorem t_406217 : LStepOk 0x406217 := keepS 0x406217 0x40621b
theorem t_40621b : LStepOk 0x40621b := ljcc8S (t := 0x40625b) (n := 0x40621d) 2 0x3e
theorem t_40621f : LStepOk 0x40621f := keepS 0x40621f 0x406223
theorem t_406223 : LStepOk 0x406223 := keepS 0x406223 0x406227
theorem t_406227 : LStepOk 0x406227 := ljcc8S (t := 0x406233) (n := 0x406229) 2 0xa
theorem t_406229 : LStepOk 0x406229 := keepS 0x406229 0x40622d
theorem t_40622d : LStepOk 0x40622d := keepS 0x40622d 0x406231
theorem t_406231 : LStepOk 0x406231 := ljcc8S (t := 0x406295) (n := 0x406233) 5 0x62
theorem t_406233 : LStepOk 0x406233 := keepS 0x406233 0x406237
theorem t_406237 : LStepOk 0x406237 := ljcc8S (t := 0x406295) (n := 0x406239) 13 0x5c
theorem t_406239 : LStepOk 0x406239 := keepS 0x406239 0x40623d
theorem t_406240 : LStepOk 0x406240 := ljcc8S (t := 0x406295) (n := 0x406242) 3 0x53
    (onF := iE (.cfLt .r8 .rax) (.idx .r8) (imp := fun _ f cond => ⟨f.1, f.2 (c3f _ cond)⟩))
theorem t_406242 : LStepOk 0x406242 := keepS 0x406242 0x406247
theorem t_406247 : LStepOk 0x406247 := ljcc8S (t := 0x406280) (n := 0x406249) 14 0x37
theorem t_40624b : LStepOk 0x40624b := keepS 0x40624b 0x40624f
theorem t_40624f : LStepOk 0x40624f := keepS 0x40624f 0x406253
theorem t_406253 : LStepOk 0x406253 := ljcc8S (t := 0x406295) (n := 0x406255) 7 0x40
theorem t_406255 : LStepOk 0x406255 := keepS 0x406255 0x406259
theorem t_406259 : LStepOk 0x406259 := ljcc8S (t := 0x406295) (n := 0x40625b) 13 0x3a
theorem t_40625b : LStepOk 0x40625b := keepS 0x40625b 0x40625f
theorem t_406262 : LStepOk 0x406262 := ljcc8S (t := 0x406295) (n := 0x406264) 3 0x31
    (onF := iE (.cfLt .r10 .rax) (.idx .r10) (imp := fun _ f cond => ⟨f.1, f.2 (c3f _ cond)⟩))
theorem t_406264 : LStepOk 0x406264 := keepS 0x406264 0x406269
theorem t_406269 : LStepOk 0x406269 := ljcc8S (t := 0x406295) (n := 0x40626b) 15 0x2a
theorem t_40626b : LStepOk 0x40626b := keepS 0x40626b 0x40626f
theorem t_406272 : LStepOk 0x406272 := ljcc8S (t := 0x406295) (n := 0x406274) 3 0x21
    (onF := iE (.cfLt .r8 .rax) (.idx .r8) (imp := fun _ f cond => ⟨f.1, f.2 (c3f _ cond)⟩))
theorem t_406274 : LStepOk 0x406274 := keepS 0x406274 0x406279
theorem t_406279 : LStepOk 0x406279 := ljcc8S (t := 0x406295) (n := 0x40627b) 13 0x1a
theorem t_40627b : LStepOk 0x40627b := keepS 0x40627b 0x406280
theorem t_406280 : LStepOk 0x406280 := keepS 0x406280 0x406283
theorem t_406286 : LStepOk 0x406286 := ljcc32S (t := 0x406120) (n := 0x40628c) 2 0xfffffe94
    (onT := iE (.cfLt .r8 .rax) (.idx .r8) (imp := fun _ f cond => ⟨f.1, f.2 (c2t _ cond)⟩))

/-! ## Steps with effects -/

/-- `lea (%r8,%rdi),%rcx`: from the decoder walk's `.base` at `0x4060d6`. -/
theorem t_4060d6 : LStepOk 0x4060d6 :=
  lgateS F406060.row4060d6 (n := 0x4060da) (cl' := .pre0)
    (move := fun {_ s _ i u _} inv sf active step pc _ eff => by
      have lea : u.regValue .rcx = s.regValue .r8 + s.regValue .rdi := by
        rw [show u.regValue .rcx = _ from eff.writes]
        show AddrMode.reg64 8 (attemptState s i.bits) +
          (AddrMode.reg64 7 (attemptState s i.bits) <<< (0 : Nat)) + BitVec.ofNat 64 0 = _
        rw [BitVec.shiftLeft_zero, BitVec.add_zero]
        rfl
      have k8 : u.regValue .r8 = s.regValue .r8 := kept (a := 0x4060d6) (by decide +kernel) inv active pc step
      have k7 : u.regValue .rdi = s.regValue .rdi := kept (a := 0x4060d6) (by decide +kernel) inv active pc step
      have ka : u.regValue .rax = s.regValue .rax := kept (a := 0x4060d6) (by decide +kernel) inv active pc step
      have c := DecProv.clause_of (DecProv.src_inv inv sf).1 active
      rw [pc] at c
      have f : DecProv.Cl.Fact .base (ctxOf s) := DecProv.source (cl := .base) (by decide) c
      simp only [DecProv.Cl.Fact, rv_ctxOf] at f
      have sum : (s.regValue .r8 + s.regValue .rdi).toNat =
          (s.regValue .r8).toNat + (s.regValue .rdi).toNat := by
        rw [BitVec.toNat_add]
        exact Nat.mod_eq_of_lt (by omega)
      show InRequest (u.regValue .rcx).toNat (u.regValue .rax).toNat ∧
        (u.regValue .rcx).toNat = (u.regValue .r8).toNat + (u.regValue .rdi).toNat
      rw [lea, k8, k7, ka, sum]
      unfold InRequest
      omega)

/-- `xor %edx,%edx`. -/
theorem t_4060de : LStepOk 0x4060de :=
  lgateS F406060.row4060de (n := 0x4060e0) (cl' := .pre1)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have w : u.regValue .rdx = 0 := by
        rw [show u.regValue .rdx = _ from eff.writes]
        simp [show modrmRm 210 = modrmReg 210 by decide]
      have f : P0 (ctxOf s) := lsource (cl := .pre0) (by decide) c
      have ks := keptAll (a := 0x4060de) (regs := [.rcx, .rax, .r8, .rdi]) (by decide +kernel)
        inv active pc step
      exact ⟨LCl.congr (cl := .pre0) rfl ks f, by rw [rv_ctxOf, w]; rfl⟩)

/-- `mov %rax,%rsi`. -/
theorem t_4060e0 : LStepOk 0x4060e0 :=
  lgateS F406060.row4060e0 (n := 0x4060e3) (cl' := .pre2)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have w : u.regValue .rsi = s.regValue .rax := eff.writes
      have f : P0 (ctxOf s) ∧ rv (ctxOf s) .rdx = 0 := lsource (cl := .pre1) (by decide) c
      have ks := keptAll (a := 0x4060e0) (regs := [.rcx, .rax, .r8, .rdi, .rdx]) (by decide +kernel)
        inv active pc step
      have g := LCl.congr (cl := .pre1) rfl ks f
      refine ⟨g.1, g.2, ?_⟩
      rw [rv_ctxOf, rv_ctxOf, w, ← get_ctxOf, ← get_ctxOf u, ks .rax (by simp)])

/-- `sub $0xf,%rsi`: no borrow means `rsi + 15 = rax`. -/
theorem t_4060e3 : LStepOk 0x4060e3 :=
  lgateS F406060.row4060e3 (n := 0x4060e7) (cl' := .pre3)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have w : u.regValue .rsi = s.regValue .rsi - BitVec.signExtend 64 (15 : BitVec 8) :=
        eff.writes
      have cf0 : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
          decide ((s.regValue .rsi).toNat < (BitVec.signExtend 64 (15 : BitVec 8)).toNat) :=
        eff.flags.1
      have f : P0 (ctxOf s) ∧ rv (ctxOf s) .rdx = 0 ∧ rv (ctxOf s) .rsi = rv (ctxOf s) .rax :=
        lsource (cl := .pre2) (by decide) c
      have ks := keptAll (a := 0x4060e3) (regs := [.rcx, .rax, .r8, .rdi, .rdx]) (by decide +kernel)
        inv active pc step
      have g := LCl.congr (cl := .pre1) rfl ks ⟨f.1, f.2.1⟩
      refine ⟨g.1, g.2, fun nc => ?_⟩
      have e15 : (BitVec.signExtend 64 (15 : BitVec 8)).toNat = 15 := by decide
      rw [cf_ctxOf, cf0, e15, decide_eq_false_iff_not] at nc
      have ra : rv (ctxOf u) .rax = rv (ctxOf s) .rax := by
        unfold rv; rw [ks .rax (by simp)]
      rw [ra, ← f.2.2, rv_ctxOf, rv_ctxOf, w, BitVec.toNat_sub, e15]
      simp only [Nat.reducePow]
      omega)

/-- `cmovae %rsi,%rdx`: `rdx = rax - 15` without the borrow, else still `0`. -/
theorem t_4060e7 : LStepOk 0x4060e7 :=
  lgateS F406060.row4060e7 (n := 0x4060eb) (cl' := .pre4)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have w : u.regValue .rdx = if condHolds 3 (StatusFlags.ofRFLAGS s.RFLAGS) = true
          then s.regValue .rsi else s.regValue .rdx := eff.writes
      have f : P0 (ctxOf s) ∧ rv (ctxOf s) .rdx = 0 ∧
          (cf (ctxOf s) = false → rv (ctxOf s) .rsi + 15 = rv (ctxOf s) .rax) :=
        lsource (cl := .pre3) (by decide) c
      have ks := keptAll (a := 0x4060e7) (regs := [.rcx, .rax, .r8, .rdi]) (by decide +kernel)
        inv active pc step
      refine ⟨LCl.congr (cl := .pre0) rfl ks f.1, ?_⟩
      have ra : rv (ctxOf u) .rax = rv (ctxOf s) .rax := by
        unfold rv; rw [ks .rax (by simp)]
      rw [ra, rv_ctxOf, w]
      rw [show condHolds 3 (StatusFlags.ofRFLAGS s.RFLAGS) = !cf (ctxOf s) by
        rw [cf_ctxOf]; cases StatusFlags.ofRFLAGS s.RFLAGS; rfl]
      cases h : cf (ctxOf s)
      · simp only [Bool.not_false, ite_true]
        have e := f.2.2 h
        rw [rv_ctxOf] at e
        omega
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have e := f.2.1
        rw [rv_ctxOf] at e
        omega)

/-- `test %rax,%rax`. -/
theorem t_4060eb : LStepOk 0x4060eb :=
  lgateS F406060.row4060eb (n := 0x4060ee) (cl' := .pre5)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rax &&& s.regValue .rax) == 0) :=
        eff.flags.2.2.2.1
      have f : P0 (ctxOf s) ∧ rv (ctxOf s) .rdx ≤ rv (ctxOf s) .rax - 15 :=
        lsource (cl := .pre4) (by decide) c
      have ks := keptAll (a := 0x4060eb) (regs := [.rcx, .rax, .r8, .rdi, .rdx]) (by decide +kernel)
        inv active pc step
      have g := LCl.congr (cl := .pre4) rfl ks f
      refine ⟨g.1, g.2, fun hz h0 => ?_⟩
      rw [zf_ctxOf, z] at hz
      rw [rv_ctxOf, kept (a := 0x4060eb) (r := .rax) (by decide +kernel) inv active pc step] at h0
      have e : s.regValue .rax = 0 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [e] at hz
      simp at hz)

/-- `add %r8,%rdi`: `rdi = buf + pos = rcx`. -/
theorem t_406103 : LStepOk 0x406103 :=
  lgateS F406060.row406103 (n := 0x406106) (cl' := .pre7)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have w : u.regValue .rdi = s.regValue .rdi + s.regValue .r8 := eff.writes
      have f : P0 (ctxOf s) ∧ rv (ctxOf s) .rdx ≤ rv (ctxOf s) .rax - 15 ∧ rv (ctxOf s) .rax ≠ 0 :=
        lsource (cl := .pre6) (by decide) c
      have kc := kept (a := 0x406103) (r := .rcx) (by decide +kernel) inv active pc step
      have ka := kept (a := 0x406103) (r := .rax) (by decide +kernel) inv active pc step
      have kd := kept (a := 0x406103) (r := .rdx) (by decide +kernel) inv active pc step
      simp only [LCl.Fact, P0, InRequest, rv_ctxOf] at f ⊢
      rw [w, kc, ka, kd, BitVec.toNat_add]
      simp only [Nat.reducePow]
      omega)

/-- `add $0x8,%rdi`. -/
theorem t_406106 : LStepOk 0x406106 :=
  lgateS F406060.row406106 (n := 0x40610a) (cl' := .pre8)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have w : u.regValue .rdi = s.regValue .rdi + BitVec.signExtend 64 (8 : BitVec 8) := eff.writes
      have f := lsource (cl := .pre7) (by decide) c
      have kc := kept (a := 0x406106) (r := .rcx) (by decide +kernel) inv active pc step
      have ka := kept (a := 0x406106) (r := .rax) (by decide +kernel) inv active pc step
      have kd := kept (a := 0x406106) (r := .rdx) (by decide +kernel) inv active pc step
      have e8 : (BitVec.signExtend 64 (8 : BitVec 8)).toNat = 8 := by decide
      simp only [LCl.Fact, G, InRequest, rv_ctxOf] at f ⊢
      rw [w, kc, ka, kd, BitVec.toNat_add, e8]
      simp only [Nat.reducePow]
      omega)

/-- `xor %r8d,%r8d`: the index starts at `0 < rax`. -/
theorem t_40610a : LStepOk 0x40610a :=
  lgateS F406060.row40610a (n := 0x40610d) (cl' := .idx .r8)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have w : u.regValue .r8 = 0 := by
        rw [show u.regValue .r8 = _ from eff.writes]
        simp [show modrmRm 192 = modrmReg 192 by decide] <;> rfl
      have f : G (ctxOf s) ∧ rv (ctxOf s) .rax ≠ 0 := lsource (cl := .pre8) (by decide) c
      have ka := kept (a := 0x40610a) (r := .rax) (by decide +kernel) inv active pc step
      refine ⟨G_kept (a := 0x40610a) (by decide +kernel) inv active pc step f.1, ?_⟩
      have h := f.2
      rw [rv_ctxOf] at h
      rw [rv_ctxOf, rv_ctxOf, w, ka]
      show 0 < _
      omega)

/-- `movzbl (%rcx,%r8,1),%r10d`: a zero-extended byte. -/
theorem t_406120 : LStepOk 0x406120 :=
  lgateS F406060.row406120 (n := 0x406125) (cl' := .byte)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have f : G (ctxOf s) ∧ rv (ctxOf s) .r8 < rv (ctxOf s) .rax :=
        lsource (cl := .idx .r8) (by decide) c
      refine ⟨G_kept (a := 0x406120) (by decide +kernel) inv active pc step f.1, ?_⟩
      rw [rv_ctxOf, show u.regValue .r10 = _ from eff.writes]
      simp only [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _))

/-- `cmp %q,%r` after `G`: below means `r < q`. -/
theorem cmpS (row : GateEffectSite) {a n : Nat} (r q : X86.Syntax.Reg)
    (pcEq : row.pc = BitVec.ofNat 64 a := by rfl) (nx : lnexts.lookup a = some n := by decide)
    (look : ltable.lookup a = some .g := by decide)
    (lookN : ltable.lookup n = some (.cfLt r q) := by decide)
    (cfE : ∀ {s u b}, (row.effect (attemptState s b)).Holds s u →
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec (s.regValue r) (s.regValue q)).CF := by
      intro s u b e; exact e.flags.1)
    (kg : (r :: q :: gRegs).all (keeps a) = true := by decide +kernel)
    (lt : a < 2 ^ 64 := by decide) : LStepOk a :=
  lgateS row pcEq nx lookN lt (move := fun {_ s _ i u _} inv _ active step pc c eff => by
    have g0 : G (ctxOf s) := lsource look c
    have ks := keptAll kg inv active pc step
    refine ⟨LCl.congr (cl := .g) rfl
      (fun x m => ks x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) g0, fun h1 => ?_⟩
    have kr : u.regValue r = s.regValue r := by
      rw [← get_ctxOf, ← get_ctxOf s]; exact ks r List.mem_cons_self
    have kq : u.regValue q = s.regValue q := by
      rw [← get_ctxOf, ← get_ctxOf s]; exact ks q (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [cf_ctxOf, cfE eff, cmp_cf, decide_eq_true_eq] at h1
    rw [rv_ctxOf, rv_ctxOf, kr, kq]
    exact h1)

theorem t_406144 : LStepOk 0x406144 := cmpS F406060.row406144 (n := 0x406147) .r8 .rdx
theorem t_406157 : LStepOk 0x406157 := cmpS F406060.row406157 (n := 0x40615a) .r8 .rax
theorem t_4061aa : LStepOk 0x4061aa := cmpS F406060.row4061aa (n := 0x4061ad) .r11 .rax
theorem t_4061d9 : LStepOk 0x4061d9 := cmpS F406060.row4061d9 (n := 0x4061dc) .r11 .rax
theorem t_40623d : LStepOk 0x40623d := cmpS F406060.row40623d (n := 0x406240) .r8 .rax
theorem t_40625f : LStepOk 0x40625f := cmpS F406060.row40625f (n := 0x406262) .r10 .rax
theorem t_40626f : LStepOk 0x40626f := cmpS F406060.row40626f (n := 0x406272) .r8 .rax
theorem t_406283 : LStepOk 0x406283 := cmpS F406060.row406283 (n := 0x406286) .r8 .rax

/-- `inc %r8` below `rax`. -/
theorem t_40616b : LStepOk 0x40616b :=
  lgateS F406060.row40616b (n := 0x40616e) (cl' := .le8)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have w : u.regValue .r8 = s.regValue .r8 + 1 := eff.writes
      have f : G (ctxOf s) ∧ rv (ctxOf s) .r8 < rv (ctxOf s) .rax :=
        lsource (cl := .idx .r8) (by decide) c
      have ka := kept (a := 0x40616b) (r := .rax) (by decide +kernel) inv active pc step
      have g := f.1
      have h := f.2
      simp only [G, InRequest, rv_ctxOf] at g h
      refine ⟨G_kept (a := 0x40616b) (by decide +kernel) inv active pc step f.1, ?_⟩
      rw [rv_ctxOf, rv_ctxOf, w, ka, BitVec.toNat_add]
      simp only [Nat.reducePow]
      have one : (1 : BitVec 64).toNat = 1 := rfl
      rw [one]
      omega)

/-- `cmp %r8,%rax`: not equal means `r8 < rax`. -/
theorem t_40616e : LStepOk 0x40616e :=
  lgateS F406060.row40616e (n := 0x406171) (cl' := .zfLe)
    (move := fun {_ s _ i u _} inv _ active step pc c eff => by
      have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          (cmpSpec (s.regValue .rax) (s.regValue .r8)).ZF := eff.flags.2.2.2.1
      have f : G (ctxOf s) ∧ rv (ctxOf s) .r8 ≤ rv (ctxOf s) .rax :=
        lsource (cl := .le8) (by decide) c
      have ks := keptAll (a := 0x40616e) (regs := [.r8, .rcx, .rax, .rdi, .rdx]) (by decide +kernel)
        inv active pc step
      have g := LCl.congr (cl := .le8) rfl ks f
      refine ⟨g.1, g.2, fun hz => ?_⟩
      have ka := kept (a := 0x40616e) (r := .rax) (by decide +kernel) inv active pc step
      have k8 := kept (a := 0x40616e) (r := .r8) (by decide +kernel) inv active pc step
      rw [zf_ctxOf, z, cmp_zf, decide_eq_false_iff_not] at hz
      rw [rv_ctxOf, rv_ctxOf, ka, k8]
      exact hz)

/-- The sources of the walk. -/
def lsrcs : List Nat := [
  0x4060d6, 0x4060da, 0x4060de, 0x4060e0, 0x4060e3, 0x4060e7, 0x4060eb, 0x4060ee, 0x4060f4,
  0x4060f8, 0x4060fc, 0x406100, 0x406103, 0x406106, 0x40610a, 0x40610d, 0x406117, 0x406120,
  0x406125, 0x406128, 0x40612a, 0x40612d, 0x406130, 0x406134, 0x40613a, 0x406140, 0x406144,
  0x406147, 0x406149, 0x40614d, 0x406152, 0x406155, 0x406157, 0x40615a, 0x406160, 0x406165,
  0x40616b, 0x40616e, 0x406171, 0x406180, 0x406188, 0x40618c, 0x40618e, 0x406192, 0x406194,
  0x406198, 0x40619e, 0x4061a1, 0x4061a6, 0x4061aa, 0x4061ad, 0x4061b3, 0x4061b8, 0x4061bf,
  0x4061c1, 0x4061c8, 0x4061ca, 0x4061ce, 0x4061d5, 0x4061d9, 0x4061dc, 0x4061e2, 0x4061e7,
  0x4061ee, 0x4061f0, 0x4061f7, 0x4061f9, 0x4061fd, 0x406204, 0x406208, 0x40620c, 0x406213,
  0x406217, 0x40621b, 0x40621f, 0x406223, 0x406227, 0x406229, 0x40622d, 0x406231, 0x406233,
  0x406237, 0x406239, 0x40623d, 0x406240, 0x406242, 0x406247, 0x40624b, 0x40624f, 0x406253,
  0x406255, 0x406259, 0x40625b, 0x40625f, 0x406262, 0x406264, 0x406269, 0x40626b, 0x40626f,
  0x406272, 0x406274, 0x406279, 0x40627b, 0x406280, 0x406283, 0x406286]

theorem allSteps : ∀ a ∈ lsrcs, LStepOk a := by
  simp only [lsrcs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨t_4060d6, t_4060da, t_4060de, t_4060e0, t_4060e3, t_4060e7, t_4060eb,
    t_4060ee, t_4060f4, t_4060f8, t_4060fc, t_406100, t_406103, t_406106,
    t_40610a, t_40610d, t_406117, t_406120, t_406125, t_406128, t_40612a,
    t_40612d, t_406130, t_406134, t_40613a, t_406140, t_406144, t_406147,
    t_406149, t_40614d, t_406152, t_406155, t_406157, t_40615a, t_406160,
    t_406165, t_40616b, t_40616e, t_406171, t_406180, t_406188, t_40618c,
    t_40618e, t_406192, t_406194, t_406198, t_40619e, t_4061a1, t_4061a6,
    t_4061aa, t_4061ad, t_4061b3, t_4061b8, t_4061bf, t_4061c1, t_4061c8,
    t_4061ca, t_4061ce, t_4061d5, t_4061d9, t_4061dc, t_4061e2, t_4061e7,
    t_4061ee, t_4061f0, t_4061f7, t_4061f9, t_4061fd, t_406204, t_406208,
    t_40620c, t_406213, t_406217, t_40621b, t_40621f, t_406223, t_406227,
    t_406229, t_40622d, t_406231, t_406233, t_406237, t_406239, t_40623d,
    t_406240, t_406242, t_406247, t_40624b, t_40624f, t_406253, t_406255,
    t_406259, t_40625b, t_40625f, t_406262, t_406264, t_406269, t_40626b,
    t_40626f, t_406272, t_406274, t_406279, t_40627b, t_406280, t_406283,
    t_406286⟩

/-! ## The walk -/

set_option maxRecDepth 32768 in
theorem lsweep0 : (Census.All.allRegions.take 20).flatten.all
    (Pid1Entries.intoOk lsrcs lzone) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem lsweep1 : ((Census.All.allRegions.drop 20).take 20).flatten.all
    (Pid1Entries.intoOk lsrcs lzone) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem lsweep2 : (((Census.All.allRegions.drop 20).drop 20).take 20).flatten.all
    (Pid1Entries.intoOk lsrcs lzone) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem lsweep3 : (((Census.All.allRegions.drop 20).drop 20).drop 20).flatten.all
    (Pid1Entries.intoOk lsrcs lzone) = true := by
  decide +kernel

theorem lsweep : Census.All.allEntries.all (Pid1Entries.intoOk lsrcs lzone) = true := by
  unfold Census.All.allEntries
  rw [← List.take_append_drop 20 Census.All.allRegions, List.flatten_append, List.all_append,
    lsweep0, Bool.true_and,
    ← List.take_append_drop 20 (Census.All.allRegions.drop 20), List.flatten_append,
    List.all_append, lsweep1, Bool.true_and,
    ← List.take_append_drop 20 ((Census.All.allRegions.drop 20).drop 20), List.flatten_append,
    List.all_append, lsweep2, Bool.true_and]
  exact lsweep3

set_option maxRecDepth 32768 in
theorem lcalls : Census.All.allEntries.all (Pid1Entries.callOk lzone) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem lzone_ok : lzone.all (fun n => ReleasePC.reached n &&
    ReleasePC.cryptoCalls.all fun row => row.2.2 != n) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem lsys_ok : (Coverage.syscallRows.map Prod.fst).all (fun n =>
    decide (n + 2 < 2 ^ 64) && (ltable.lookup (n + 2)).isNone) = true := by decide +kernel

theorem lbounds : ∀ n ∈ lzone, ReleasePC.reached n = true ∧
    ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n := by
  intro n mem
  have ok := List.all_eq_true.mp lzone_ok n mem
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ok
  exact ⟨ok.1, ok.2⟩

theorem lclause_completed {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (v : BitVec 64) : LClause (entry.complete v).RIP.toNat (entry.complete v) := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst :=
    List.mem_map.mpr ⟨_, regs.row, rfl⟩
  have ok := List.all_eq_true.mp lsys_ok _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
  unfold LClause
  rw [Census.syscallComplete_rip, rip, Pid1Entries.Tail.toNat_add_two, Nat.mod_eq_of_lt ok.1, ok.2]
  trivial

theorem lsrc_boot {b s} (loaded : sBoot installed gateElf b = some s) : LSrcInv s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  intro ctx vis
  rw [Control.activeContext sel.1 sel.2] at vis
  cases Option.some.inj vis
  have at_ : (ThreadContext.capture s).RIP.toNat = 0x400000 := by
    change s.RIP.toNat = 0x400000
    rw [bm.entry]
    rfl
  unfold LClause
  rw [at_]
  trivial

/-- One selected PID-1 step keeps the clause at the successor. -/
theorem lclause_step {h s w i u es} (inv : Invariant installed h s w)
    (sf : SourceFacts h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (selU : Control.selected u) (held : LSrcInv s) :
    LClause u.RIP.toNat (ctxOf u) := by
  cases look : ltable.lookup u.RIP.toNat with
  | none =>
    unfold LClause
    rw [look]
    trivial
  | some cl =>
    have target : u.RIP.toNat ∈ lzone := lzone_eq ▸ List.mem_map.mpr ⟨_, mem_of_lookup look, rfl⟩
    rcases Pid1Entries.Wipe.into_cryptoS lsrcs lzone lsweep lcalls lbounds inv sf active step selU
        target with src | ⟨f, tail, head, call, landed⟩
    · exact allSteps _ src inv sf active step rfl
        (held (ctxOf s) (Control.activeContext active.1 active.2))
    · exfalso
      rcases Pid1Entries.readCall_continuation (h := h) (by rw [head]; exact List.mem_cons_self)
          call with ⟨_, cont⟩ | ⟨_, cont⟩ <;>
        (rw [landed, cont] at target; exact absurd target (by decide))

/-- `LSrcInv` at every reachable state. -/
theorem lsrc_inv {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) : LSrcInv s := by
  refine (History.historyOfInvariant (A := fun h s => SourceFacts h s → LSrcInv s)
    (fun _ loaded _ => lsrc_boot loaded) ?_ inv).1 sf
  intro h e held _ w source step sfU
  have sfS : SourceFacts h e.before := src_prefix sfU (tail := []) rfl
  have heldS : LSrcInv e.before := held sfS
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    intro ctx vis
    rcases Census.pid1_run_row_or_syscall source active step with
      row | ⟨task, entry, found, phase, _⟩
    · have selU := Pid1Entries.selected_of_row row active
      cases Pid1Entries.visible_selected selU vis
      exact lclause_step source sfS active step selU heldS
    · rw [Pid1Entries.hidden_of_carries found (Or.inl phase)] at vis
      cases vis
  · have mi := sfS.machine
    obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers source mi step
      (fun i eq sel => own ⟨i, eq, sel⟩)
    intro ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact heldS ctx old
    · exact lclause_completed (Sub.Pid1Stack.measured_of_carries mi found carries) v

/-- The clause at the successor of an ordinary run. -/
theorem RunAfter.lclause {h s w i u} (r : RunAfter h s w i u) :
    LClause u.RIP.toNat (ctxOf u) :=
  lclause_step r.inv r.src r.on r.step r.after (lsrc_inv r.inv r.src)

/-- The clause `cl` at a residue successor at `p`. -/
theorem factAt {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p) {cl : LCl}
    (look : ltable.lookup p.toNat = some cl) : cl.Fact (ctxOf u) := by
  have c := RunAfter.lclause r
  rw [rip] at c
  exact lsource look c

/-! ## The read-only data segment (as `IndirectDispatch.rodata_readable`, not imported here) -/

private def rodataSeg : Loader.LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩

private theorem rodataSeg_mem : rodataSeg ∈ Qemu.image.loads :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private theorem rodata_readable {h s} (images : Control.ImageLayout h s)
    (current : s.external.current = some pid1) (t : Task) (found : s.external.task? pid1 = some t)
    (a : BitVec 64) (n : Nat) (lo : 0x407000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x407318) :
    Readable s.external a n := by
  refine ⟨by change a.toNat + n ≤ 2^47; omega, ?_⟩
  intro j lt
  have bound : a.toNat + j - 0x407000 < rodataSeg.memsz := by change _ < 0x318; omega
  obtain ⟨space, m, bp, vm, page, backing, perm, _⟩ := images.segment rodataSeg_mem bound
  have active : LinuxUserProofs.Memory.space s.external = space := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, current,
      found, images.taskSpace t found, vm]
  have addr : rodataSeg.vaddr + (a.toNat + j - 0x407000) = a.toNat + j := by
    change 0x407000 + _ = _; omega
  refine ⟨m, by simpa only [active, addr] using page, ?_⟩
  change m.pagePermissions.allows .read = true
  cases kind : m.kind <;> cases state : m.fileState <;>
    simp [AddressSpace.Mapping.pagePermissions, backing, kind, state, perm, rodataSeg,
      AddressSpace.Permissions.allows, Loader.LoadSegment.permissions, Loader.PF_R, Loader.PF_W,
      Loader.PF_X]

private theorem rodataRead {h s w i u} (r : RunAfter h s w i u) {t : KernelState}
    (frame : Control.GuardFrame t u) (j : StepInputs) {a : BitVec 64} {n : Nat}
    (lo : 0x407000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x407318) :
    Readable (attemptState t j.bits).external a n := by
  obtain ⟨layout, _⟩ := parent_run_layout r.inv r.src r.target r.on.1 r.step
  obtain ⟨task, found⟩ : ∃ t, u.external.task? pid1 = some t := by
    cases e : u.external.task? pid1 with
    | none =>
      have live := r.after.2
      rw [e] at live
      exact (Bool.noConfusion live)
    | some t => exact ⟨_, rfl⟩
  exact (frame.readable a n).2 (rodata_readable layout r.after.1 task found a n lo hi)

/-! ## The guards -/

/-- `[B + X + d]` with the bytes in the gate BSS. -/
theorem sibGuard {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {b x : BitVec 4}
    {d : Disp} (B X : X86.Syntax.Reg) {D L wd : Nat} {eff : KernelState → X86Proofs.Effect}
    (hb : ∀ st : KernelState, AddrMode.reg64 b st = st.regValue B)
    (hx : ∀ st : KernelState, AddrMode.reg64 x st = st.regValue X)
    (hd : d.value.toNat = D)
    (bound : 0x408000 ≤ ((u.regValue B).toNat + (u.regValue X).toNat + D) % 18446744073709551616 ∧
      ((u.regValue B).toNat + (u.regValue X).toNat + D) % 18446744073709551616 + wd ≤ 0x554728)
    (noMem : ∀ st : KernelState, ((eff st).components.all fun c => !c.isMem) = true) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataLoadPre p
        (fun s => AddrMode.addr (.sib b (some x) 0 d) s (p + BitVec.ofNat 64 L)) wd))
      eff (attemptState t k.bits) (attemptState t k.bits).external := by
  have facts := r.facts frame k
  rw [rip] at facts
  have sb : (attemptState t k.bits).regValue B = u.regValue B := frame.regValue B
  have sx : (attemptState t k.bits).regValue X = u.regValue X := frame.regValue X
  have e : (AddrMode.addr (.sib b (some x) 0 d) (attemptState t k.bits)
      (p + BitVec.ofNat 64 L)).toNat =
      ((u.regValue B).toNat + (u.regValue X).toNat + D) % 18446744073709551616 := by
    change (AddrMode.reg64 b (attemptState t k.bits) +
      (AddrMode.reg64 x (attemptState t k.bits) <<< (0 : Nat)) + d.value).toNat = _
    rw [hb, hx, sb, sx, BitVec.shiftLeft_zero, BitVec.toNat_add, BitVec.toNat_add, hd]
    simp only [Nat.reducePow]
    omega
  exact load_guard_of_read facts.rip (facts.read _ wd (by rw [e]; exact bound.1)
    (by rw [e]; exact bound.2)) (noMem _)

/-- A byte `[rcx + X]` with `X < rax` (clause `idx X`). -/
theorem byteBound {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {X : X86.Syntax.Reg} (look : ltable.lookup p.toNat = some (.idx X) := by decide +kernel) :
    0x408000 ≤ ((u.regValue .rcx).toNat + (u.regValue X).toNat + 0) % 18446744073709551616 ∧
      ((u.regValue .rcx).toNat + (u.regValue X).toNat + 0) % 18446744073709551616 + 1 ≤
        0x554728 := by
  have f := factAt r rip look
  simp only [LCl.Fact, G, InRequest, rv_ctxOf] at f
  omega

/-- The ASCII block word `[rdi + r8]` with `r8 < rdx ≤ rax - 15` (clause `blk`). -/
theorem blkBound {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    (look : ltable.lookup p.toNat = some .blk := by decide +kernel) (D : Nat)
    (hD : D = 0 ∨ D = 18446744073709551608) :
    0x408000 ≤ ((u.regValue .rdi).toNat + (u.regValue .r8).toNat + D) % 18446744073709551616 ∧
      ((u.regValue .rdi).toNat + (u.regValue .r8).toNat + D) % 18446744073709551616 + 8 ≤
        0x554728 := by
  have f := factAt r rip look
  simp only [LCl.Fact, G, InRequest, rv_ctxOf] at f
  omega

/-- `[r10 + 0x40714f]` with `r10 < 256` (clause `byte`): a byte of the UTF-8 width table in the
read-only data. -/
theorem tableGuard {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {L : Nat}
    {eff : KernelState → X86Proofs.Effect}
    (noMem : ∀ st : KernelState, ((eff st).components.all fun c => !c.isMem) = true)
    (look : ltable.lookup p.toNat = some .byte := by decide +kernel) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataLoadPre p
        (fun s => AddrMode.addr (.base 10 (.d32 0x40714f)) s (p + BitVec.ofNat 64 L)) 1))
      eff (attemptState t k.bits) (attemptState t k.bits).external := by
  have f := factAt r rip look
  simp only [LCl.Fact, rv_ctxOf] at f
  have facts := r.facts frame k
  rw [rip] at facts
  have sr : (attemptState t k.bits).regValue .r10 = u.regValue .r10 := frame.regValue .r10
  have b : ((attemptState t k.bits).regValue .r10).toNat < 256 := by
    rw [sr]; exact f.2
  have e : ∀ nx : BitVec 64, (AddrMode.addr (.base 10 (.d32 0x40714f)) (attemptState t k.bits)
      nx).toNat = ((attemptState t k.bits).regValue .r10).toNat + 0x40714f := fun nx => by
    change ((attemptState t k.bits).regValue .r10 + (Disp.d32 0x40714f).value).toNat = _
    rw [BitVec.toNat_add, show (Disp.d32 0x40714f).value.toNat = 0x40714f by decide +kernel]
    simp only [Nat.reducePow]
    omega
  exact load_guard_of_read facts.rip (rodataRead r frame k (by rw [e]; omega) (by rw [e]; omega))
    (noMem _)

private theorem loc_406120 : Control.locate 0x406120 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 13, 55, Img.Fn.f_406060.b13 Img.place_f_406060⟩ := by
  kernel_rfl
private theorem loc_406149 : Control.locate 0x406149 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 18, 66, Img.Fn.f_406060.b18 Img.place_f_406060⟩ := by
  kernel_rfl
private theorem loc_40614d : Control.locate 0x40614d = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 18, 67, Img.Fn.f_406060.b18 Img.place_f_406060⟩ := by
  kernel_rfl
private theorem loc_406160 : Control.locate 0x406160 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 20, 72, Img.Fn.f_406060.b20 Img.place_f_406060⟩ := by
  kernel_rfl
private theorem loc_406180 : Control.locate 0x406180 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 23, 78, Img.Fn.f_406060.b23 Img.place_f_406060⟩ := by
  kernel_rfl
private theorem loc_4061b3 : Control.locate 0x4061b3 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 28, 90, Img.Fn.f_406060.b28 Img.place_f_406060⟩ := by
  kernel_rfl
private theorem loc_4061e2 : Control.locate 0x4061e2 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 33, 101, Img.Fn.f_406060.b33 Img.place_f_406060⟩ := by
  kernel_rfl
private theorem loc_406242 : Control.locate 0x406242 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 46, 128, Img.Fn.f_406060.b46 Img.place_f_406060⟩ := by
  kernel_rfl
private theorem loc_406264 : Control.locate 0x406264 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 51, 139, Img.Fn.f_406060.b51 Img.place_f_406060⟩ := by
  kernel_rfl
private theorem loc_406274 : Control.locate 0x406274 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 53, 144, Img.Fn.f_406060.b53 Img.place_f_406060⟩ := by
  kernel_rfl

end TstrLoop

open TstrLoop in
/-- `movzbl (%rcx,%r8,1),%r10d`. -/
theorem guard_406120 : ResidueGuard 0x406120 :=
  residue_at (p := 0x406120) rfl loc_406120 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b13
    exact sibGuard r rip frame k .rcx .r8 (fun _ => rfl) (fun _ => rfl) rfl (byteBound r rip)
      (fun _ => by rfl)

open TstrLoop in
/-- `mov (%rdi,%r8,1),%r10`: an ASCII block word. -/
theorem guard_406149 : ResidueGuard 0x406149 :=
  residue_at (p := 0x406149) rfl loc_406149 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b18
    exact sibGuard r rip frame k .rdi .r8 (fun _ => rfl) (fun _ => rfl) rfl
      (blkBound r rip (by decide +kernel) 0 (.inl rfl)) (fun _ => by rfl)

open TstrLoop in
/-- `or -0x8(%rdi,%r8,1),%r10`: the block's first word. -/
theorem guard_40614d : ResidueGuard 0x40614d :=
  residue_at (p := 0x40614d) rfl loc_40614d fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b18
    exact sibGuard r rip frame k .rdi .r8 (fun _ => rfl) (fun _ => rfl) (by decide +kernel)
      (blkBound r rip (by decide +kernel) 18446744073709551608 (.inr rfl)) (fun _ => by rfl)

open TstrLoop in
/-- `cmpb $0x0,(%rcx,%r8,1)`. -/
theorem guard_406160 : ResidueGuard 0x406160 :=
  residue_at (p := 0x406160) rfl loc_406160 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b20
    exact sibGuard r rip frame k .rcx .r8 (fun _ => rfl) (fun _ => rfl) rfl (byteBound r rip)
      (fun _ => by rfl)

open TstrLoop in
/-- `movzbl 0x40714f(%r10),%r11d`: the UTF-8 width table in the read-only data. -/
theorem guard_406180 : ResidueGuard 0x406180 :=
  residue_at (p := 0x406180) rfl loc_406180 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b23
    exact tableGuard r rip frame k (fun _ => by rfl)

open TstrLoop in
/-- `movzbl (%rcx,%r11,1),%r11d`: the second byte of a three-byte sequence. -/
theorem guard_4061b3 : ResidueGuard 0x4061b3 :=
  residue_at (p := 0x4061b3) rfl loc_4061b3 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b28
    exact sibGuard r rip frame k .rcx .r11 (fun _ => rfl) (fun _ => rfl) rfl (byteBound r rip)
      (fun _ => by rfl)

open TstrLoop in
/-- `movzbl (%rcx,%r11,1),%r11d`: the second byte of a four-byte sequence. -/
theorem guard_4061e2 : ResidueGuard 0x4061e2 :=
  residue_at (p := 0x4061e2) rfl loc_4061e2 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b33
    exact sibGuard r rip frame k .rcx .r11 (fun _ => rfl) (fun _ => rfl) rfl (byteBound r rip)
      (fun _ => by rfl)

open TstrLoop in
/-- `cmpb $0xbf,(%rcx,%r8,1)`: a continuation byte. -/
theorem guard_406242 : ResidueGuard 0x406242 :=
  residue_at (p := 0x406242) rfl loc_406242 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b46
    exact sibGuard r rip frame k .rcx .r8 (fun _ => rfl) (fun _ => rfl) rfl (byteBound r rip)
      (fun _ => by rfl)

open TstrLoop in
/-- `cmpb $0xbf,(%rcx,%r10,1)`: a continuation byte. -/
theorem guard_406264 : ResidueGuard 0x406264 :=
  residue_at (p := 0x406264) rfl loc_406264 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b51
    exact sibGuard r rip frame k .rcx .r10 (fun _ => rfl) (fun _ => rfl) rfl (byteBound r rip)
      (fun _ => by rfl)

open TstrLoop in
/-- `cmpb $0xc0,(%rcx,%r8,1)`: a continuation byte. -/
theorem guard_406274 : ResidueGuard 0x406274 :=
  residue_at (p := 0x406274) rfl loc_406274 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b53
    exact sibGuard r rip frame k .rcx .r8 (fun _ => rfl) (fun _ => rfl) rfl (byteBound r rip)
      (fun _ => by rfl)

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
