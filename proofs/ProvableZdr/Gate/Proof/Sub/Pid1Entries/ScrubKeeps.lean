import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P2
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

/-! # The record scrub keeps the session's control bytes (`ScrubKeeps`)

The record scrub (`0x40108a .. 0x40113d`) zeroes the session block in strides of 19 bytes
(`movb $0, k(%rax)`, `k < 19`, `rax = 0x5510e1, 0x5510f4, …` up to `0x554722`), then the first
`r14` bytes of the receive buffer `0x4510c0`: byte by byte up to the next multiple of 8, then in
strides of 8. The write census gives each of these stores only as `.regDisp 0 k 1`. The loop
invariants below bound `rax` at every store, so no store reaches the chunk index, the descriptor
and the state byte (`0x5510d8 .. 0x5510e0`): the session wipe writes at or above `0x5510e1`, the
body wipe below `0x4510c0 + r14 ≤ 0x5510d8`.

The invariants are clauses on PID 1's visible context (`Clause`), kept by every edge (`inv_of`):
other edges keep the visible context or show a completed syscall entry, whose PC is outside the
scrub; PID 1's own instructions are checked one by one. The bound on `r14` at the body wipe is a
premise (`ScrubLength`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Scrub
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus
open Sub.SealSite (Kept kept_of_effect writesOnly)

/-! ### Statements -/

/-- Fact supplied by `Sub.Kept.scrubLength`: at the body wipe's first instruction
`r14` holds a frame length the main loop has checked. -/
def ScrubLength : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x4010ef →
    (s.regValue .r14).toNat ≤ 0x100010

/-- The 28 register-relative stores of the record scrub. -/
def scrubStores : List Nat :=
  [0x401091, 0x401094, 0x401098, 0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac, 0x4010b0,
   0x4010b4, 0x4010b8, 0x4010bc, 0x4010c0, 0x4010c4, 0x4010c8, 0x4010cc, 0x4010d0, 0x4010d4,
   0x4010d8, 0x4010ff, 0x401117, 0x40111a, 0x40111e, 0x401122, 0x401126, 0x40112a, 0x40112e,
   0x401132]

/-- PID 1's own instruction at a store of the record scrub keeps the chunk index, the descriptor
and the state byte (`0x5510d8 .. 0x5510e0`). -/
def ScrubKeeps : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    s.RIP.toNat ∈ scrubStores → Engine.step P s (.run i) = .next u es →
    ∀ a, 0x5510d8 ≤ a → a < 0x5510e1 → Control.gateByte u a = Control.gateByte s a

/-! ### Clauses -/

abbrev ctxOf (s : KernelState) : Ctx := Machine.ThreadContext.capture s

/-- A register of a context, as a number. -/
abbrev rv (ctx : Ctx) (r : X86.Syntax.Reg) : Nat := (ctx.get r).toNat

/-- The register facts of the scrub, on `rax`, `rcx`, `r14`. -/
inductive RegShape
  | sess | sessAdded | len | lenA | tail | tailInc | words | wordsLea | word | wordAdded
  deriving DecidableEq

def RegFact : RegShape → Nat → Nat → Nat → Prop
  | .sess, a, _, _ => 0x5510e1 ≤ a ∧ a < 0x554722 ∧ (a - 0x5510e1) % 19 = 0
  | .sessAdded, a, _, _ => 0x5510e1 ≤ a ∧ a ≤ 0x554722 ∧ (a - 0x5510e1) % 19 = 0
  | .len, _, c, r => c = r ∧ r ≤ 0x100018
  | .lenA, a, c, r => c = r ∧ r ≤ 0x100018 ∧ a = 0x4510c0
  | .tail, a, c, r => r ≤ 0x100018 ∧ 1 ≤ c ∧ a + c = 0x4510c0 + r % 8 ∧ 0x4510c0 ≤ a
  | .tailInc, a, c, r => r ≤ 0x100018 ∧ 1 ≤ c ∧ a + c = 0x4510c1 + r % 8 ∧ 0x4510c0 < a
  | .words, a, _, r => r ≤ 0x100018 ∧ a = 0x4510c0 + r % 8
  | .wordsLea, a, _, r => r ≤ 0x100018 ∧ a = 0x4510c0 + r % 8 ∧ 8 ≤ r
  | .word, a, c, _ => c ≤ 0x5510d8 ∧ a + 8 ≤ c ∧ (c - a) % 8 = 0 ∧ 0x4510c0 ≤ a
  | .wordAdded, a, c, _ => c ≤ 0x5510d8 ∧ a ≤ c ∧ (c - a) % 8 = 0 ∧ 0x4510c0 ≤ a

/-- The clause at a PC: register facts, or at a conditional jump the facts owed at its target
and at its fall-through. -/
inductive Shape
  | reg (sh : RegShape)
  | jcc (cc : BitVec 4) (taken fall : Option RegShape)
  deriving DecidableEq

def OptFact : Option RegShape → Ctx → Prop
  | none, _ => True
  | some sh, ctx => RegFact sh (rv ctx .rax) (rv ctx .rcx) (rv ctx .r14)

def Fact : Shape → Ctx → Prop
  | .reg sh, ctx => OptFact (some sh) ctx
  | .jcc cc t f, ctx => (Taken cc ctx → OptFact t ctx) ∧ (¬ Taken cc ctx → OptFact f ctx)

def shapeTable : List (Nat × Shape) := [
  (0x401091, .reg .sess), (0x401094, .reg .sess), (0x401098, .reg .sess),
  (0x40109c, .reg .sess), (0x4010a0, .reg .sess), (0x4010a4, .reg .sess),
  (0x4010a8, .reg .sess), (0x4010ac, .reg .sess), (0x4010b0, .reg .sess),
  (0x4010b4, .reg .sess), (0x4010b8, .reg .sess), (0x4010bc, .reg .sess),
  (0x4010c0, .reg .sess), (0x4010c4, .reg .sess), (0x4010c8, .reg .sess),
  (0x4010cc, .reg .sess), (0x4010d0, .reg .sess), (0x4010d4, .reg .sess),
  (0x4010d8, .reg .sess), (0x4010dc, .reg .sess),
  (0x4010e0, .reg .sessAdded), (0x4010e6, .jcc 5 (some .sess) none),
  (0x4010f2, .reg .len), (0x4010f9, .reg .lenA), (0x4010fd, .jcc 4 (some .words) (some .tail)),
  (0x4010ff, .reg .tail), (0x401102, .reg .tail), (0x401105, .reg .tailInc),
  (0x401108, .jcc 5 (some .tail) (some .words)), (0x40110a, .reg .words),
  (0x40110e, .jcc 2 none (some .wordsLea)), (0x401110, .reg .wordsLea),
  (0x401117, .reg .word), (0x40111a, .reg .word), (0x40111e, .reg .word),
  (0x401122, .reg .word), (0x401126, .reg .word), (0x40112a, .reg .word),
  (0x40112e, .reg .word), (0x401132, .reg .word), (0x401136, .reg .word),
  (0x40113a, .reg .wordAdded), (0x40113d, .jcc 5 (some .word) none)]

/-- The PCs that carry a clause. -/
def zonePCs : List Nat := shapeTable.map Prod.fst

/-- The PCs from which PID 1 enters a PC that carries a clause: the clause PCs and the two
instructions that set up a loop (`mov $0x5510e1, %rax`; `mov %r14, %rcx`). -/
def srcNat : List Nat :=
  [0x40108a, 0x4010ef,
   0x401091, 0x401094, 0x401098, 0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac, 0x4010b0,
   0x4010b4, 0x4010b8, 0x4010bc, 0x4010c0, 0x4010c4, 0x4010c8, 0x4010cc, 0x4010d0, 0x4010d4,
   0x4010d8, 0x4010dc, 0x4010e0, 0x4010e6,
   0x4010f2, 0x4010f9, 0x4010fd, 0x4010ff, 0x401102, 0x401105, 0x401108, 0x40110a, 0x40110e,
   0x401110,
   0x401117, 0x40111a, 0x40111e, 0x401122, 0x401126, 0x40112a, 0x40112e, 0x401132, 0x401136,
   0x40113a, 0x40113d]

def Clause (pc : Nat) (ctx : Ctx) : Prop :=
  match shapeTable.lookup pc with
  | none => True
  | some sh => Fact sh ctx

/-- The scrub's invariant: its clause at PID 1's visible context. -/
def Inv (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → Clause ctx.RIP.toNat ctx

/-! ### Small facts -/

theorem source {ctx : Ctx} {a : Nat} {sh : Shape} (look : shapeTable.lookup a = some sh)
    (c : Clause a ctx) : Fact sh ctx := by
  unfold Clause at c
  rw [look] at c
  exact c

theorem land {u : KernelState} {next : BitVec 64} (sh : Shape) (rip : u.RIP = next)
    (look : shapeTable.lookup next.toNat = some sh) (fact : Fact sh (ctxOf u)) :
    Clause u.RIP.toNat (ctxOf u) := by
  unfold Clause
  rw [rip, look]
  exact fact

theorem rv_keep {d : X86.Syntax.Reg} {s u : KernelState} (k : Kept d s u) (r : X86.Syntax.Reg)
    (ne : r ≠ d) : rv (ctxOf u) r = rv (ctxOf s) r :=
  congrArg BitVec.toNat (k.regs r ne)

theorem rv_add {ctx ctx' : Ctx} {r r0 : X86.Syntax.Reg} {y : BitVec 64} {k : Nat}
    (val : ctx'.get r = ctx.get r0 + y) (hy : y.toNat = k)
    (small : rv ctx r0 + k < 0x10000000000000000) : rv ctx' r = rv ctx r0 + k := by
  unfold rv at small ⊢
  rw [val, BitVec.toNat_add, hy]
  exact Nat.mod_eq_of_lt small

theorem rv_sub_one {ctx ctx' : Ctx} {r r0 : X86.Syntax.Reg} (val : ctx'.get r = ctx.get r0 - 1)
    (pos : 1 ≤ rv ctx r0) : rv ctx' r = rv ctx r0 - 1 := by
  have le : (1 : BitVec 64) ≤ ctx.get r0 := by
    rw [BitVec.le_def]
    exact pos
  unfold rv
  rw [val, BitVec.toNat_sub_of_le le]
  rfl

theorem toNat_and_seven (x : BitVec 64) : (x &&& 7).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and]
  have seven : (7 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
  rw [seven, Nat.and_two_pow_sub_one_eq_mod]

theorem eq_zero_iff {x : BitVec 64} : x = 0 ↔ x.toNat = 0 :=
  ⟨fun e => by rw [e]; rfl, fun e => BitVec.eq_of_toNat_eq e⟩

theorem sub_eq_zero_iff {x y : BitVec 64} : x - y = 0 ↔ x = y := by
  constructor
  · intro zero
    have back := BitVec.sub_add_cancel x y
    rw [zero] at back
    simpa using back.symm
  · rintro rfl
    exact BitVec.sub_self _

theorem taken2 (ctx : Ctx) : Taken 2 ctx ↔ (StatusFlags.ofRFLAGS ctx.RFLAGS).CF = true := Iff.rfl

theorem taken4 (ctx : Ctx) : Taken 4 ctx ↔ (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = true := Iff.rfl

theorem taken5 (ctx : Ctx) : Taken 5 ctx ↔ (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = false := by
  change (!(StatusFlags.ofRFLAGS ctx.RFLAGS).ZF) = true ↔ _
  simp

theorem effectAt (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc) : (row.effect (attemptState s i.bits)).Holds s u :=
  (WriteCensus.gateStepExactBacking row inv.endpoint.refined.machine active pc step).1

/-! ### One instruction -/

/-- PID 1's own instruction at `a`, under the clause at `a`, lands on its target's clause. -/
def StepOk (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
    Clause a (ctxOf s) → Clause u.RIP.toNat (ctxOf u)

/-- A row that assigns no register and lands on a PC with the same register clause. -/
theorem keepStep (row : GateEffectSite) (a : Nat) (next : BitVec 64) (sh : RegShape)
    (rowpc : row.pc.toNat = a := by rfl)
    (look : shapeTable.lookup a = some (.reg sh) := by decide)
    (lookN : shapeTable.lookup next.toNat = some (.reg sh) := by decide)
    (rip : ∀ st, (row.effect st).rip = next := by intro _; rfl)
    (onlyA : ∀ st, writesOnly (row.effect st).components .rax = true := by intro _; rfl)
    (onlyB : ∀ st, writesOnly (row.effect st).components .rbx = true := by intro _; rfl) :
    StepOk a := by
  intro h s w i u es inv active step pc c
  have eff := effectAt row inv active step (BitVec.eq_of_toNat_eq (pc.trans rowpc.symm))
  have kA : Kept .rax s u := kept_of_effect eff (onlyA _)
  have kB : Kept .rbx s u := kept_of_effect eff (onlyB _)
  have e : ∀ r, rv (ctxOf u) r = rv (ctxOf s) r := by
    intro r
    by_cases ra : r = .rax
    · subst ra
      exact rv_keep kB _ (by decide)
    · exact rv_keep kA r ra
  have fact : Fact (.reg sh) (ctxOf s) := source look c
  refine land _ (eff.rip.trans (rip _)) lookN ?_
  show RegFact sh (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  rw [e, e, e]
  exact fact

/-- A conditional jump: the registers are kept and the clause owed at the PC it takes holds. -/
theorem jccStep (f : JumpForm) (a : BitVec 64) (cc : BitVec 4) (t fl : Option RegShape)
    (look : shapeTable.lookup a.toNat = some (.jcc cc t fl) := by decide)
    (form : (∃ d, f = .jcc8 cc d) ∨ (∃ d, f = .jcc32 cc d) := by
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩)
    (checked : f.check a = true := by decide +kernel)
    (lookT : shapeTable.lookup (f.target a).toNat = t.map Shape.reg := by decide)
    (lookF : shapeTable.lookup (BitVec.add a (BitVec.ofNat 64 f.length)).toNat =
      fl.map Shape.reg := by decide)
    (range : 0x400000 ≤ a.toNat ∧ a.toNat < 0x407000 := by decide) : StepOk a.toNat := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have lo : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 := by rw [at_]; exact range
  obtain ⟨_, _, gpr, target⟩ := Receive.jumpForm_step_exact f inv.endpoint.refined.machine active
    lo.1 lo.2 (by rw [at_]; exact checked) step
  have e : ∀ r, rv (ctxOf u) r = rv (ctxOf s) r := fun r => by
    show (u.regValue r).toNat = (s.regValue r).toNat
    unfold X86.State.regValue
    simp only [gpr]
  have rip : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then f.target s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 f.length) := by
    rcases form with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> exact target
  have move : ∀ (o : Option RegShape) (x : BitVec 64), u.RIP = x →
      shapeTable.lookup x.toNat = o.map Shape.reg → OptFact o (ctxOf s) →
      Clause u.RIP.toNat (ctxOf u) := by
    intro o x ux lk fact
    unfold Clause
    rw [ux, lk]
    cases o with
    | none => trivial
    | some sh =>
      show RegFact sh (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
      rw [e, e, e]
      exact fact
  have fact : Fact (.jcc cc t fl) (ctxOf s) := source look c
  obtain ⟨cT, cF⟩ := fact
  by_cases tk : Taken cc (ctxOf s)
  · have cond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true := tk
    rw [cond, at_] at rip
    simp only [↓reduceIte] at rip
    exact move t _ rip lookT (cT tk)
  · have cond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
      cases h' : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
      | false => rfl
      | true => exact (tk h').elim
    rw [cond, at_] at rip
    simp only [Bool.false_eq_true, ↓reduceIte] at rip
    exact move fl _ rip lookF (cF tk)

/-! #### The session wipe -/

theorem s_08a : StepOk 0x40108a := by
  intro h s w i u es inv active step pc _
  have at_ : s.RIP = 0x40108a := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row40108a inv active step at_
  have rax : (ctxOf u).get .rax = 0x5510e1 := eff.writes
  have urip : u.RIP = 0x401091 := eff.rip
  refine land (.reg .sess) urip (by decide) ?_
  show RegFact .sess (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  have a' : rv (ctxOf u) .rax = 0x5510e1 := by unfold rv; rw [rax]; rfl
  exact ⟨by omega, by omega, by omega⟩

theorem s_0dc : StepOk 0x4010dc := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4010dc := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row4010dc inv active step at_
  have rax : (ctxOf u).get .rax = (ctxOf s).get .rax + (0x13 : BitVec 8).signExtend 64 :=
    eff.writes
  have fact : Fact (.reg .sess) (ctxOf s) := source (by decide) c
  obtain ⟨lo, hi, md⟩ := fact
  have urip : u.RIP = 0x4010e0 := eff.rip
  refine land (.reg .sessAdded) urip (by decide) ?_
  show RegFact .sessAdded (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  have y : ((0x13 : BitVec 8).signExtend 64).toNat = 0x13 := by decide +kernel
  have a' : rv (ctxOf u) .rax = rv (ctxOf s) .rax + 0x13 := rv_add rax y (by omega)
  have shift : rv (ctxOf s) .rax + 0x13 - 0x5510e1 = (rv (ctxOf s) .rax - 0x5510e1) + 19 := by
    omega
  refine ⟨by omega, by omega, ?_⟩
  rw [a', shift, Nat.add_mod_right]
  exact md

theorem s_0e0 : StepOk 0x4010e0 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4010e0 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row4010e0 inv active step at_
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rax - (0x554722 : BitVec 32).signExtend 64 == 0) := eff.flags.2.2.2.1
  have fact : Fact (.reg .sessAdded) (ctxOf s) := source (by decide) c
  obtain ⟨lo, hi, md⟩ := fact
  have urip : u.RIP = 0x4010e6 := eff.rip
  refine land (.jcc 5 (some .sess) none) urip (by decide) ⟨fun tk => ?_, fun _ => trivial⟩
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := (taken5 _).mp tk
  rw [zf, beq_eq_false_iff_ne, ne_eq, sub_eq_zero_iff] at z
  have ne : rv (ctxOf s) .rax ≠ 0x554722 := fun eq => z (BitVec.eq_of_toNat_eq eq)
  show RegFact .sess (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  rw [rv_keep k .rax (by decide)]
  exact ⟨lo, by omega, md⟩

/-! #### The body wipe -/

theorem s_0ef_at {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat = 0x4010ef)
    (_c : Clause 0x4010ef (ctxOf s))
    (len : (s.regValue .r14).toNat ≤ 0x100010) : Clause u.RIP.toNat (ctxOf u) := by
  have at_ : s.RIP = 0x4010ef := BitVec.eq_of_toNat_eq pc
  have bound : rv (ctxOf s) .r14 ≤ 0x100010 := len
  have eff := effectAt F400980P2.row4010ef inv active step at_
  have k : Kept .rcx s u := kept_of_effect eff rfl
  have rcx : (ctxOf u).get .rcx = (ctxOf s).get .r14 := eff.writes
  have urip : u.RIP = 0x4010f2 := eff.rip
  refine land (.reg .len) urip (by decide) ?_
  show RegFact .len (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  have c' : rv (ctxOf u) .rcx = rv (ctxOf s) .r14 := by unfold rv; rw [rcx]
  have r' := rv_keep k .r14 (by decide)
  exact ⟨by omega, by omega⟩

theorem s_0f2 : StepOk 0x4010f2 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4010f2 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row4010f2 inv active step at_
  have k : Kept .rax s u := kept_of_effect eff rfl
  have rax : (ctxOf u).get .rax = 0x4510c0 := eff.writes
  have fact : Fact (.reg .len) (ctxOf s) := source (by decide) c
  obtain ⟨cr, rb⟩ := fact
  have urip : u.RIP = 0x4010f9 := eff.rip
  refine land (.reg .lenA) urip (by decide) ?_
  show RegFact .lenA (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  have a' : rv (ctxOf u) .rax = 0x4510c0 := by unfold rv; rw [rax]; rfl
  have c' := rv_keep k .rcx (by decide)
  have r' := rv_keep k .r14 (by decide)
  exact ⟨by omega, by omega, by omega⟩

theorem s_0f9 : StepOk 0x4010f9 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4010f9 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row4010f9 inv active step at_
  have k : Kept .rcx s u := kept_of_effect eff rfl
  have rcx : (ctxOf u).get .rcx = (ctxOf s).get .rcx &&& (7 : BitVec 8).signExtend 64 :=
    eff.writes
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rcx &&& (7 : BitVec 8).signExtend 64 == 0) := eff.flags.2.2.2.1
  have seven : (7 : BitVec 8).signExtend 64 = 7 := rfl
  have c' : rv (ctxOf u) .rcx = rv (ctxOf s) .rcx % 8 := by
    unfold rv
    rw [rcx, seven, toNat_and_seven]
  have zero : Taken 4 (ctxOf u) ↔ rv (ctxOf u) .rcx = 0 := by
    rw [taken4]
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true ↔ _
    rw [zf, beq_iff_eq, ← rcx]
    exact eq_zero_iff
  have fact : Fact (.reg .lenA) (ctxOf s) := source (by decide) c
  obtain ⟨cr, rb, ra⟩ := fact
  have a' := rv_keep k .rax (by decide)
  have r' := rv_keep k .r14 (by decide)
  have urip : u.RIP = 0x4010fd := eff.rip
  refine land (.jcc 4 (some .words) (some .tail)) urip (by decide) ⟨fun tk => ?_, fun nt => ?_⟩
  · have z := zero.mp tk
    show RegFact .words (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
    exact ⟨by omega, by omega⟩
  · have z : rv (ctxOf u) .rcx ≠ 0 := fun e => nt (zero.mpr e)
    show RegFact .tail (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem s_102 : StepOk 0x401102 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x401102 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row401102 inv active step at_
  have k : Kept .rax s u := kept_of_effect eff rfl
  have rax : (ctxOf u).get .rax = (ctxOf s).get .rax + 1 := eff.writes
  have fact : Fact (.reg .tail) (ctxOf s) := source (by decide) c
  obtain ⟨rb, c1, sum, alo⟩ := fact
  have a' : rv (ctxOf u) .rax = rv (ctxOf s) .rax + 1 := rv_add rax rfl (by omega)
  have c' := rv_keep k .rcx (by decide)
  have r' := rv_keep k .r14 (by decide)
  have urip : u.RIP = 0x401105 := eff.rip
  refine land (.reg .tailInc) urip (by decide) ?_
  show RegFact .tailInc (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem s_105 : StepOk 0x401105 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x401105 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row401105 inv active step at_
  have k : Kept .rcx s u := kept_of_effect eff rfl
  have rcx : (ctxOf u).get .rcx = (ctxOf s).get .rcx - 1 := eff.writes
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((ctxOf s).get .rcx - 1 == 0) :=
    eff.flags.2.2.2.1
  have fact : Fact (.reg .tailInc) (ctxOf s) := source (by decide) c
  obtain ⟨rb, c1, sum, alo⟩ := fact
  have c' : rv (ctxOf u) .rcx = rv (ctxOf s) .rcx - 1 := rv_sub_one rcx c1
  have a' := rv_keep k .rax (by decide)
  have r' := rv_keep k .r14 (by decide)
  have zero : Taken 5 (ctxOf u) ↔ rv (ctxOf u) .rcx ≠ 0 := by
    rw [taken5]
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false ↔ _
    rw [zf, beq_eq_false_iff_ne, ← rcx, ne_eq, ne_eq, eq_zero_iff]
  have urip : u.RIP = 0x401108 := eff.rip
  refine land (.jcc 5 (some .tail) (some .words)) urip (by decide) ⟨fun tk => ?_, fun nt => ?_⟩
  · have z := zero.mp tk
    show RegFact .tail (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
    exact ⟨by omega, by omega, by omega, by omega⟩
  · have z : rv (ctxOf u) .rcx = 0 := Classical.byContradiction fun ne => nt (zero.mpr ne)
    show RegFact .words (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
    exact ⟨by omega, by omega⟩

theorem s_10a : StepOk 0x40110a := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x40110a := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row40110a inv active step at_
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
      decide ((((ctxOf s).get .r14).setWidth 32).toNat < ((8 : BitVec 8).signExtend 32).toNat) :=
    eff.flags.1
  have fact : Fact (.reg .words) (ctxOf s) := source (by decide) c
  obtain ⟨rb, ra⟩ := fact
  have urip : u.RIP = 0x40110e := eff.rip
  refine land (.jcc 2 none (some .wordsLea)) urip (by decide) ⟨fun _ => trivial, fun nt => ?_⟩
  have notc : (StatusFlags.ofRFLAGS u.RFLAGS).CF = false := by
    cases e : (StatusFlags.ofRFLAGS u.RFLAGS).CF with
    | false => rfl
    | true => exact absurd ((taken2 _).mpr e) nt
  rw [cf, decide_eq_false_iff_not] at notc
  have narrow : (((ctxOf s).get .r14).setWidth 32).toNat = rv (ctxOf s) .r14 := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt rb (by decide))
  have eight : ((8 : BitVec 8).signExtend 32).toNat = 8 := rfl
  rw [narrow, eight] at notc
  show RegFact .wordsLea (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  rw [rv_keep k .rax (by decide), rv_keep k .r14 (by decide)]
  exact ⟨rb, ra, by omega⟩

theorem s_110 : StepOk 0x401110 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x401110 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row401110 inv active step at_
  have k : Kept .rcx s u := kept_of_effect eff rfl
  have rcx : (ctxOf u).get .rcx = (ctxOf s).get .r14 + (0x4510c0 : BitVec 32).signExtend 64 :=
    eff.writes
  have fact : Fact (.reg .wordsLea) (ctxOf s) := source (by decide) c
  obtain ⟨rb, ra, r8⟩ := fact
  have c' : rv (ctxOf u) .rcx = rv (ctxOf s) .r14 + 0x4510c0 := rv_add rcx rfl (by omega)
  have a' := rv_keep k .rax (by decide)
  have urip : u.RIP = 0x401117 := eff.rip
  refine land (.reg .word) urip (by decide) ?_
  show RegFact .word (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem s_136 : StepOk 0x401136 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x401136 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row401136 inv active step at_
  have k : Kept .rax s u := kept_of_effect eff rfl
  have rax : (ctxOf u).get .rax = (ctxOf s).get .rax + (0x8 : BitVec 8).signExtend 64 :=
    eff.writes
  have fact : Fact (.reg .word) (ctxOf s) := source (by decide) c
  obtain ⟨cb, ac, md, alo⟩ := fact
  have a' : rv (ctxOf u) .rax = rv (ctxOf s) .rax + 8 := rv_add rax rfl (by omega)
  have c' := rv_keep k .rcx (by decide)
  have urip : u.RIP = 0x40113a := eff.rip
  refine land (.reg .wordAdded) urip (by decide) ?_
  show RegFact .wordAdded (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem s_13a : StepOk 0x40113a := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x40113a := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P2.row40113a inv active step at_
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((ctxOf s).get .rax - (ctxOf s).get .rcx == 0) :=
    eff.flags.2.2.2.1
  have fact : Fact (.reg .wordAdded) (ctxOf s) := source (by decide) c
  obtain ⟨cb, ac, md, alo⟩ := fact
  have urip : u.RIP = 0x40113d := eff.rip
  refine land (.jcc 5 (some .word) none) urip (by decide) ⟨fun tk => ?_, fun _ => trivial⟩
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := (taken5 _).mp tk
  rw [zf, beq_eq_false_iff_ne, ne_eq, sub_eq_zero_iff] at z
  have ne : rv (ctxOf s) .rax ≠ rv (ctxOf s) .rcx := fun eq => z (BitVec.eq_of_toNat_eq eq)
  show RegFact .word (rv (ctxOf u) .rax) (rv (ctxOf u) .rcx) (rv (ctxOf u) .r14)
  rw [rv_keep k .rax (by decide), rv_keep k .rcx (by decide)]
  exact ⟨cb, by omega, md, alo⟩

/-! #### All sources -/

set_option maxHeartbeats 2000000 in
theorem allStepsExcept : ∀ a ∈ srcNat, if a = 0x4010ef then True else StepOk a := by
  simp +decide only [srcNat, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, ↓reduceIte, true_and]
  exact ⟨s_08a,
    keepStep F400980P2.row401091 0x401091 0x401094 .sess,
    keepStep F400980P2.row401094 0x401094 0x401098 .sess,
    keepStep F400980P2.row401098 0x401098 0x40109c .sess,
    keepStep F400980P2.row40109c 0x40109c 0x4010a0 .sess,
    keepStep F400980P2.row4010a0 0x4010a0 0x4010a4 .sess,
    keepStep F400980P2.row4010a4 0x4010a4 0x4010a8 .sess,
    keepStep F400980P2.row4010a8 0x4010a8 0x4010ac .sess,
    keepStep F400980P2.row4010ac 0x4010ac 0x4010b0 .sess,
    keepStep F400980P2.row4010b0 0x4010b0 0x4010b4 .sess,
    keepStep F400980P2.row4010b4 0x4010b4 0x4010b8 .sess,
    keepStep F400980P2.row4010b8 0x4010b8 0x4010bc .sess,
    keepStep F400980P2.row4010bc 0x4010bc 0x4010c0 .sess,
    keepStep F400980P2.row4010c0 0x4010c0 0x4010c4 .sess,
    keepStep F400980P2.row4010c4 0x4010c4 0x4010c8 .sess,
    keepStep F400980P2.row4010c8 0x4010c8 0x4010cc .sess,
    keepStep F400980P2.row4010cc 0x4010cc 0x4010d0 .sess,
    keepStep F400980P2.row4010d0 0x4010d0 0x4010d4 .sess,
    keepStep F400980P2.row4010d4 0x4010d4 0x4010d8 .sess,
    keepStep F400980P2.row4010d8 0x4010d8 0x4010dc .sess,
    s_0dc, s_0e0,
    jccStep (.jcc8 5 0xa9) 0x4010e6 5 (some .sess) none,
    s_0f2, s_0f9,
    jccStep (.jcc8 4 0x0b) 0x4010fd 4 (some .words) (some .tail),
    keepStep F400980P2.row4010ff 0x4010ff 0x401102 .tail,
    s_102, s_105,
    jccStep (.jcc8 5 0xf5) 0x401108 5 (some .tail) (some .words),
    s_10a,
    jccStep (.jcc8 2 0x2f) 0x40110e 2 none (some .wordsLea),
    s_110,
    keepStep F400980P2.row401117 0x401117 0x40111a .word,
    keepStep F400980P2.row40111a 0x40111a 0x40111e .word,
    keepStep F400980P2.row40111e 0x40111e 0x401122 .word,
    keepStep F400980P2.row401122 0x401122 0x401126 .word,
    keepStep F400980P2.row401126 0x401126 0x40112a .word,
    keepStep F400980P2.row40112a 0x40112a 0x40112e .word,
    keepStep F400980P2.row40112e 0x40112e 0x401132 .word,
    keepStep F400980P2.row401132 0x401132 0x401136 .word,
    s_136, s_13a,
    jccStep (.jcc8 5 0xd8) 0x40113d 5 (some .word) none⟩

theorem allStepsAt {a : Nat} (mem : a ∈ srcNat) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat = a)
    (c : Clause a (ctxOf s)) (len : a = 0x4010ef → (s.regValue .r14).toNat ≤ 0x100010) :
    Clause u.RIP.toNat (ctxOf u) := by
  by_cases eq : a = 0x4010ef
  · rw [eq] at c
    exact s_0ef_at inv active step (pc.trans eq) c (len eq)
  · have ordinary := allStepsExcept a mem
    rw [ite_eq_right eq] at ordinary
    exact ordinary inv active step pc c

theorem allSteps (len : ScrubLength) : ∀ a ∈ srcNat, StepOk a := by
  intro a mem h s w i u es inv active step pc c
  apply allStepsAt mem inv active step pc c
  rintro rfl
  exact len inv active (BitVec.eq_of_toNat_eq pc)

/-! ### The invariant -/

set_option maxRecDepth 32768 in
private theorem sweep : All.allEntries.all (intoOk srcNat zonePCs) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem callsChecked : All.allEntries.all (callOk zonePCs) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem lists_checked :
    (zonePCs.all fun n => ReleasePC.reached n && decide (n < 0x4011a0)) = true ∧
    ((Coverage.syscallRows.map Prod.fst).all fun n =>
      decide (n + 2 < 2 ^ 64) && (shapeTable.lookup (n + 2)).isNone) = true ∧
    shapeTable.lookup 0x400000 = none := by
  decide +kernel

theorem mem_of_lookup {α : Type} {l : List (Nat × α)} {n : Nat} {x : α}
    (look : l.lookup n = some x) : (n, x) ∈ l := by
  induction l with
  | nil => simp at look
  | cons y l ih =>
    obtain ⟨m, c⟩ := y
    rw [List.lookup_cons] at look
    split at look
    · rename_i eq
      cases look
      obtain rfl : n = m := by simpa using eq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih look)

theorem toNat_add_two (pc : BitVec 64) : (BitVec.add pc 2).toNat = (pc.toNat + 2) % 2 ^ 64 := by
  change (pc + 2).toNat = _
  rw [BitVec.toNat_add]
  rfl

/-- A completed syscall entry returns outside the scrub. -/
theorem clause_completed {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (v : BitVec 64) : Clause (entry.complete v).RIP.toNat (entry.complete v) := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst :=
    List.mem_map.mpr ⟨_, regs.row, rfl⟩
  have ok := List.all_eq_true.mp lists_checked.2.1 _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
  unfold Clause
  rw [syscallComplete_rip, rip, toNat_add_two, Nat.mod_eq_of_lt ok.1, ok.2]
  trivial

theorem Inv.boot {b s} (loaded : sBoot installed gateElf b = some s) : Inv s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  intro ctx vis
  rw [Control.activeContext sel.1 sel.2] at vis
  cases Option.some.inj vis
  have at_ : (Machine.ThreadContext.capture s).RIP.toNat = 0x400000 := by
    change s.RIP.toNat = 0x400000
    rw [bm.entry]
    rfl
  unfold Clause
  rw [at_, lists_checked.2.2]
  trivial

/-- The scrub's invariant at every reached state. -/
theorem inv_of (p : Premises) (len : ScrubLength) {h s w} (inv : Invariant installed h s w) :
    Inv s := by
  refine (History.historyOfInvariant (A := fun _ s => Inv s) (fun _ loaded => Inv.boot loaded)
    ?_ inv).1
  intro h e held _ w source step
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    intro ctx vis
    rcases pid1_run_row_or_syscall source active step with row | ⟨task, entry, found, phase, _⟩
    · have selU := selected_of_row row active
      cases visible_selected selU vis
      cases look : shapeTable.lookup u.RIP.toNat with
      | none =>
        show Clause u.RIP.toNat (ctxOf u)
        unfold Clause
        rw [look]
        trivial
      | some sh =>
        have target : u.RIP.toNat ∈ zonePCs := List.mem_map.mpr ⟨_, mem_of_lookup look, rfl⟩
        have bounds : ∀ n ∈ zonePCs, ReleasePC.reached n = true ∧ n < 0x4011a0 := by
          intro n mem
          have ok := List.all_eq_true.mp lists_checked.1 n mem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
          exact ok
        rcases into_gen p srcNat zonePCs sweep callsChecked bounds source active step selU target
          with src | ⟨f, tail, head, call, landed⟩
        · have c : Clause s.RIP.toNat (ctxOf s) :=
            held (ctxOf s) (Control.activeContext active.1 active.2)
          exact allSteps len _ src source active step rfl c
        · exfalso
          rcases readCall_continuation (h := h) (by rw [head]; exact List.mem_cons_self) call with
            ⟨_, cont⟩ | ⟨_, cont⟩ <;>
            (rw [landed, cont] at target; exact absurd target (by decide))
    · rw [hidden_of_carries found (Or.inl phase)] at vis
      cases vis
  · have mi := p.machine source
    obtain ⟨frame, _⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers source mi step
      (fun i eq sel => own ⟨i, eq, sel⟩)
    intro ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact held ctx old
    · exact clause_completed (Sub.Pid1Stack.measured_of_carries mi found carries) v

/-! ### The stores -/

/-- PID 1's own store at `a`, under the clause at `a`, keeps `0x5510d8 .. 0x5510e0`. -/
def StoreOk (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = a →
    Clause a (ctxOf s) → Engine.step P s (.run i) = .next u es →
    ∀ x, 0x5510d8 ≤ x → x < 0x5510e1 → Control.gateByte u x = Control.gateByte s x

theorem storeOk {a k : BitVec 64} (spec : WriteSpec a (.regDisp 0 k 1)) (sh : RegShape)
    (kn : Nat)
    (far : ∀ A C R, RegFact sh A C R →
      A + kn < 0x10000000000000000 ∧ (0x5510e1 ≤ A ∨ A + kn < 0x5510d8))
    (look : shapeTable.lookup a.toNat = some (.reg sh) := by decide)
    (kv : k.toNat = kn := by rfl) : StoreOk a.toNat := by
  intro h s w i u es inv active pc c step x lo hi
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have fact : Fact (.reg sh) (ctxOf s) := source look c
  obtain ⟨small, side⟩ := far _ _ _ fact
  refine (spec inv active at_ step).1 x ?_
  rintro ⟨j, jlt, eq⟩
  obtain rfl : j = 0 := by omega
  have addr : (gpr64 s 0 + k + BitVec.ofNat 64 0).toNat = rv (ctxOf s) .rax + kn := by
    have g : (gpr64 s 0).toNat = rv (ctxOf s) .rax := rfl
    have z : (BitVec.ofNat 64 0 : BitVec 64).toNat = 0 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, kv, g, z, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt small]
  rw [addr] at eq
  omega

theorem sessFar (kn : Nat) (le : kn ≤ 18) : ∀ A C R, RegFact .sess A C R →
    A + kn < 0x10000000000000000 ∧ (0x5510e1 ≤ A ∨ A + kn < 0x5510d8) := by
  intro A C R fact
  obtain ⟨lo, hi, _⟩ := fact
  exact ⟨by omega, .inl lo⟩

theorem tailFar : ∀ A C R, RegFact .tail A C R →
    A + 0 < 0x10000000000000000 ∧ (0x5510e1 ≤ A ∨ A + 0 < 0x5510d8) := by
  intro A C R fact
  obtain ⟨rb, c1, sum, _⟩ := fact
  exact ⟨by omega, .inr (by omega)⟩

theorem wordFar (kn : Nat) (le : kn ≤ 7) : ∀ A C R, RegFact .word A C R →
    A + kn < 0x10000000000000000 ∧ (0x5510e1 ≤ A ∨ A + kn < 0x5510d8) := by
  intro A C R fact
  obtain ⟨cb, ac, _, _⟩ := fact
  exact ⟨by omega, .inr (by omega)⟩

set_option maxHeartbeats 2000000 in
theorem stores_ok : ∀ a ∈ scrubStores, StoreOk a := by
  simp only [scrubStores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨storeOk W400980P2.write401091 .sess 0 (sessFar 0 (by decide)),
    storeOk W400980P2.write401094 .sess 1 (sessFar 1 (by decide)),
    storeOk W400980P2.write401098 .sess 2 (sessFar 2 (by decide)),
    storeOk W400980P2.write40109c .sess 3 (sessFar 3 (by decide)),
    storeOk W400980P2.write4010a0 .sess 4 (sessFar 4 (by decide)),
    storeOk W400980P2.write4010a4 .sess 5 (sessFar 5 (by decide)),
    storeOk W400980P2.write4010a8 .sess 6 (sessFar 6 (by decide)),
    storeOk W400980P2.write4010ac .sess 7 (sessFar 7 (by decide)),
    storeOk W400980P2.write4010b0 .sess 8 (sessFar 8 (by decide)),
    storeOk W400980P2.write4010b4 .sess 9 (sessFar 9 (by decide)),
    storeOk W400980P2.write4010b8 .sess 10 (sessFar 10 (by decide)),
    storeOk W400980P2.write4010bc .sess 11 (sessFar 11 (by decide)),
    storeOk W400980P2.write4010c0 .sess 12 (sessFar 12 (by decide)),
    storeOk W400980P2.write4010c4 .sess 13 (sessFar 13 (by decide)),
    storeOk W400980P2.write4010c8 .sess 14 (sessFar 14 (by decide)),
    storeOk W400980P2.write4010cc .sess 15 (sessFar 15 (by decide)),
    storeOk W400980P2.write4010d0 .sess 16 (sessFar 16 (by decide)),
    storeOk W400980P2.write4010d4 .sess 17 (sessFar 17 (by decide)),
    storeOk W400980P2.write4010d8 .sess 18 (sessFar 18 (by decide)),
    storeOk W400980P2.write4010ff .tail 0 tailFar,
    storeOk W400980P2.write401117 .word 0 (wordFar 0 (by decide)),
    storeOk W400980P2.write40111a .word 1 (wordFar 1 (by decide)),
    storeOk W400980P2.write40111e .word 2 (wordFar 2 (by decide)),
    storeOk W400980P2.write401122 .word 3 (wordFar 3 (by decide)),
    storeOk W400980P2.write401126 .word 4 (wordFar 4 (by decide)),
    storeOk W400980P2.write40112a .word 5 (wordFar 5 (by decide)),
    storeOk W400980P2.write40112e .word 6 (wordFar 6 (by decide)),
    storeOk W400980P2.write401132 .word 7 (wordFar 7 (by decide))⟩

/-- `ScrubKeeps` from the walk's main-proof premises and the bound on `r14` at the body wipe. -/
theorem scrubKeeps_of (p : Premises) (len : ScrubLength) : ScrubKeeps := by
  intro h s w i u es inv active mem step
  exact stores_ok _ mem inv active rfl
    (inv_of p len inv (ctxOf s) (Control.activeContext active.1 active.2)) step

end ProvableZdr.Gate.Proof.Pid1Entries.Scrub
