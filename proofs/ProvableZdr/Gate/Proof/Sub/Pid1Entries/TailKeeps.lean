import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.WriteCensus.SpecialRows
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

/-! # The WEIGHTS tail keeps the model descriptor (`WeightsTailKeeps`)

The register-relative stores on the WEIGHTS tail that the write census gives only by register:
main's body wipe (`0x400dca .. 0x400e18`), the four REP STOS of `record_phase` and
`wipe_images`, and ten stores of `gate_phase` (the exit wipe after a failed decrypt and the chunk
index store). None of them reaches the model descriptor `0x5510dc .. 0x5510df`.

* Main's body wipe zeroes the first `r14` bytes of the receive buffer `0x4510c0`, byte by byte up
  to a multiple of 8, then in strides of 8. A register walk (`Inv`, the same shape as the record
  scrub's in `ScrubKeeps.lean`) bounds `rcx` below `0x4510c0 + r14 ≤ 0x5510d8`; the bound on
  `r14` at `0x400dca` is a premise (`BodyLength`).
* A REP STOS stays inside its fixed region: the machine invariant's `ScrubProgress` gives its
  start, count and remaining length.
* The `gate_phase` stores are an explicit premise (`PhaseStoresKeep`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Tail
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Control (StosRegion stosRemaining stosWidth)

/-! ### Statements -/

/-- The register-relative stores of the WEIGHTS tail (the list). -/
def weightsTailStores : List Nat :=
  [0x403216, 0x4013c0, 0x4013d0, 0x4013d3, 0x4013d7, 0x4013db, 0x4013df, 0x4013e3, 0x4013e7,
   0x4013eb, 0x40003b, 0x40005a, 0x40006d, 0x400080, 0x400dda, 0x400df2, 0x400df5, 0x400df9,
   0x400dfd, 0x400e01, 0x400e05, 0x400e09, 0x400e0d]

/-- PID 1's own instruction at a register-relative store of the WEIGHTS tail keeps the model
descriptor `0x5510dc .. 0x5510df`. -/
def WeightsTailKeeps : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → siteAt h s = .weights →
    s.RIP.toNat ∈ weightsTailStores → Engine.step P s (.run i) = .next u es →
    ∀ a, 0x5510dc ≤ a → a < 0x5510e0 → Control.gateByte u a = Control.gateByte s a

/-- The ten `gate_phase` stores of the list: the exit wipe after a failed WEIGHTS decrypt
(`0x4013c0`, `0x4013d0 .. 0x4013eb`) and the chunk index store (`0x403216`). -/
def phaseStores : List Nat :=
  [0x403216, 0x4013c0, 0x4013d0, 0x4013d3, 0x4013d7, 0x4013db, 0x4013df, 0x4013e3, 0x4013e7,
   0x4013eb]

/-- Premise (open): the `gate_phase` stores of the WEIGHTS tail keep the model descriptor. -/
def PhaseStoresKeep : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → siteAt h s = .weights →
    s.RIP.toNat ∈ phaseStores → Engine.step P s (.run i) = .next u es →
    ∀ a, 0x5510dc ≤ a → a < 0x5510e0 → Control.gateByte u a = Control.gateByte s a

/-- At main's body wipe `r14` holds a checked frame length. -/
def BodyLength : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400dca →
    (s.regValue .r14).toNat ≤ 0x100010

/-! ### Clauses of main's body wipe

`A` is the pointer `rcx`, `C` the count or end `rdx`, `R` the length `r14`. -/

abbrev Ctx := Machine.ThreadContext

abbrev ctxOf (s : KernelState) : Ctx := Machine.ThreadContext.capture s

abbrev rv (ctx : Ctx) (r : X86.Syntax.Reg) : Nat := (ctx.get r).toNat

inductive RegShape
  | len | lenA | tail | tailInc | words | wordsLea | word | wordAdded
  deriving DecidableEq

def RegFact : RegShape → Nat → Nat → Nat → Prop
  | .len, _, c, r => c = r ∧ r ≤ 0x100018
  | .lenA, a, c, r => c = r ∧ r ≤ 0x100018 ∧ a = 0x4510c0
  | .tail, a, c, r => r ≤ 0x100018 ∧ 1 ≤ c ∧ a + c = 0x4510c0 + r % 8 ∧ 0x4510c0 ≤ a
  | .tailInc, a, c, r => r ≤ 0x100018 ∧ 1 ≤ c ∧ a + c = 0x4510c1 + r % 8 ∧ 0x4510c0 < a
  | .words, a, _, r => r ≤ 0x100018 ∧ a = 0x4510c0 + r % 8
  | .wordsLea, a, _, r => r ≤ 0x100018 ∧ a = 0x4510c0 + r % 8 ∧ 8 ≤ r
  | .word, a, c, _ => c ≤ 0x5510d8 ∧ a + 8 ≤ c ∧ (c - a) % 8 = 0 ∧ 0x4510c0 ≤ a
  | .wordAdded, a, c, _ => c ≤ 0x5510d8 ∧ a ≤ c ∧ (c - a) % 8 = 0 ∧ 0x4510c0 ≤ a

inductive Shape
  | reg (sh : RegShape)
  | jcc (cc : BitVec 4) (taken fall : Option RegShape)
  deriving DecidableEq

def OptFact : Option RegShape → Ctx → Prop
  | none, _ => True
  | some sh, ctx => RegFact sh (rv ctx .rcx) (rv ctx .rdx) (rv ctx .r14)

def Fact : Shape → Ctx → Prop
  | .reg sh, ctx => OptFact (some sh) ctx
  | .jcc cc t f, ctx => (Taken cc ctx → OptFact t ctx) ∧ (¬ Taken cc ctx → OptFact f ctx)

def shapeTable : List (Nat × Shape) := [
  (0x400dcd, .reg .len), (0x400dd4, .reg .lenA), (0x400dd8, .jcc 4 (some .words) (some .tail)),
  (0x400dda, .reg .tail), (0x400ddd, .reg .tail), (0x400de0, .reg .tailInc),
  (0x400de3, .jcc 5 (some .tail) (some .words)), (0x400de5, .reg .words),
  (0x400de9, .jcc 2 none (some .wordsLea)), (0x400deb, .reg .wordsLea),
  (0x400df2, .reg .word), (0x400df5, .reg .word), (0x400df9, .reg .word),
  (0x400dfd, .reg .word), (0x400e01, .reg .word), (0x400e05, .reg .word),
  (0x400e09, .reg .word), (0x400e0d, .reg .word), (0x400e11, .reg .word),
  (0x400e15, .reg .wordAdded), (0x400e18, .jcc 5 (some .word) none)]

def zonePCs : List Nat := shapeTable.map Prod.fst

/-- The clause PCs and the instruction that starts the wipe (`mov %r14, %rdx`). -/
def srcNat : List Nat :=
  [0x400dca, 0x400dcd, 0x400dd4, 0x400dd8, 0x400dda, 0x400ddd, 0x400de0, 0x400de3, 0x400de5,
   0x400de9, 0x400deb, 0x400df2, 0x400df5, 0x400df9, 0x400dfd, 0x400e01, 0x400e05, 0x400e09,
   0x400e0d, 0x400e11, 0x400e15, 0x400e18]

def Clause (pc : Nat) (ctx : Ctx) : Prop :=
  match shapeTable.lookup pc with
  | none => True
  | some sh => Fact sh ctx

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

def StepOk (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
    Clause a (ctxOf s) → Clause u.RIP.toNat (ctxOf u)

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
  show RegFact sh (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
  rw [e, e, e]
  exact fact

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
      show RegFact sh (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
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

/-- The wipe's first instruction from the bound on `r14` at that state. -/
theorem s_dca_at {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat = 0x400dca)
    (len : (s.regValue .r14).toNat ≤ 0x100010) : Clause u.RIP.toNat (ctxOf u) := by
  have at_ : s.RIP = 0x400dca := BitVec.eq_of_toNat_eq pc
  have bound : rv (ctxOf s) .r14 ≤ 0x100010 := len
  have eff := effectAt F400980P1.row400dca inv active step at_
  have k : Kept .rdx s u := kept_of_effect eff rfl
  have rdx : (ctxOf u).get .rdx = (ctxOf s).get .r14 := eff.writes
  have urip : u.RIP = 0x400dcd := eff.rip
  refine land (.reg .len) urip (by decide) ?_
  show RegFact .len (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
  have c' : rv (ctxOf u) .rdx = rv (ctxOf s) .r14 := by unfold rv; rw [rdx]
  have r' := rv_keep k .r14 (by decide)
  exact ⟨by omega, by omega⟩

theorem s_dcd : StepOk 0x400dcd := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400dcd := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P1.row400dcd inv active step at_
  have k : Kept .rcx s u := kept_of_effect eff rfl
  have rcx : (ctxOf u).get .rcx = 0x4510c0 := eff.writes
  have fact : Fact (.reg .len) (ctxOf s) := source (by decide) c
  obtain ⟨cr, rb⟩ := fact
  have urip : u.RIP = 0x400dd4 := eff.rip
  refine land (.reg .lenA) urip (by decide) ?_
  show RegFact .lenA (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
  have a' : rv (ctxOf u) .rcx = 0x4510c0 := by unfold rv; rw [rcx]; rfl
  have c' := rv_keep k .rdx (by decide)
  have r' := rv_keep k .r14 (by decide)
  exact ⟨by omega, by omega, by omega⟩

theorem s_dd4 : StepOk 0x400dd4 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400dd4 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P1.row400dd4 inv active step at_
  have k : Kept .rdx s u := kept_of_effect eff rfl
  have rdx : (ctxOf u).get .rdx = (ctxOf s).get .rdx &&& (7 : BitVec 8).signExtend 64 :=
    eff.writes
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rdx &&& (7 : BitVec 8).signExtend 64 == 0) := eff.flags.2.2.2.1
  have seven : (7 : BitVec 8).signExtend 64 = 7 := rfl
  have c' : rv (ctxOf u) .rdx = rv (ctxOf s) .rdx % 8 := by
    unfold rv
    rw [rdx, seven, toNat_and_seven]
  have zero : Taken 4 (ctxOf u) ↔ rv (ctxOf u) .rdx = 0 := by
    rw [taken4]
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true ↔ _
    rw [zf, beq_iff_eq, ← rdx]
    exact eq_zero_iff
  have fact : Fact (.reg .lenA) (ctxOf s) := source (by decide) c
  obtain ⟨cr, rb, ra⟩ := fact
  have a' := rv_keep k .rcx (by decide)
  have r' := rv_keep k .r14 (by decide)
  have urip : u.RIP = 0x400dd8 := eff.rip
  refine land (.jcc 4 (some .words) (some .tail)) urip (by decide) ⟨fun tk => ?_, fun nt => ?_⟩
  · have z := zero.mp tk
    show RegFact .words (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
    exact ⟨by omega, by omega⟩
  · have z : rv (ctxOf u) .rdx ≠ 0 := fun e => nt (zero.mpr e)
    show RegFact .tail (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem s_ddd : StepOk 0x400ddd := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400ddd := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P1.row400ddd inv active step at_
  have k : Kept .rcx s u := kept_of_effect eff rfl
  have rcx : (ctxOf u).get .rcx = (ctxOf s).get .rcx + 1 := eff.writes
  have fact : Fact (.reg .tail) (ctxOf s) := source (by decide) c
  obtain ⟨rb, c1, sum, alo⟩ := fact
  have a' : rv (ctxOf u) .rcx = rv (ctxOf s) .rcx + 1 := rv_add rcx rfl (by omega)
  have c' := rv_keep k .rdx (by decide)
  have r' := rv_keep k .r14 (by decide)
  have urip : u.RIP = 0x400de0 := eff.rip
  refine land (.reg .tailInc) urip (by decide) ?_
  show RegFact .tailInc (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem s_de0 : StepOk 0x400de0 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400de0 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P1.row400de0 inv active step at_
  have k : Kept .rdx s u := kept_of_effect eff rfl
  have rdx : (ctxOf u).get .rdx = (ctxOf s).get .rdx - 1 := eff.writes
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((ctxOf s).get .rdx - 1 == 0) :=
    eff.flags.2.2.2.1
  have fact : Fact (.reg .tailInc) (ctxOf s) := source (by decide) c
  obtain ⟨rb, c1, sum, alo⟩ := fact
  have c' : rv (ctxOf u) .rdx = rv (ctxOf s) .rdx - 1 := rv_sub_one rdx c1
  have a' := rv_keep k .rcx (by decide)
  have r' := rv_keep k .r14 (by decide)
  have zero : Taken 5 (ctxOf u) ↔ rv (ctxOf u) .rdx ≠ 0 := by
    rw [taken5]
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false ↔ _
    rw [zf, beq_eq_false_iff_ne, ← rdx, ne_eq, ne_eq, eq_zero_iff]
  have urip : u.RIP = 0x400de3 := eff.rip
  refine land (.jcc 5 (some .tail) (some .words)) urip (by decide) ⟨fun tk => ?_, fun nt => ?_⟩
  · have z := zero.mp tk
    show RegFact .tail (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
    exact ⟨by omega, by omega, by omega, by omega⟩
  · have z : rv (ctxOf u) .rdx = 0 := Classical.byContradiction fun ne => nt (zero.mpr ne)
    show RegFact .words (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
    exact ⟨by omega, by omega⟩

theorem s_de5 : StepOk 0x400de5 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400de5 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P1.row400de5 inv active step at_
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
      decide ((((ctxOf s).get .r14).setWidth 32).toNat < ((8 : BitVec 8).signExtend 32).toNat) :=
    eff.flags.1
  have fact : Fact (.reg .words) (ctxOf s) := source (by decide) c
  obtain ⟨rb, ra⟩ := fact
  have urip : u.RIP = 0x400de9 := eff.rip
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
  show RegFact .wordsLea (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
  rw [rv_keep k .rcx (by decide), rv_keep k .r14 (by decide)]
  exact ⟨rb, ra, by omega⟩

theorem s_deb : StepOk 0x400deb := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400deb := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P1.row400deb inv active step at_
  have k : Kept .rdx s u := kept_of_effect eff rfl
  have rdx : (ctxOf u).get .rdx = (ctxOf s).get .r14 + (0x4510c0 : BitVec 32).signExtend 64 :=
    eff.writes
  have fact : Fact (.reg .wordsLea) (ctxOf s) := source (by decide) c
  obtain ⟨rb, ra, r8⟩ := fact
  have y : ((0x4510c0 : BitVec 32).signExtend 64).toNat = 0x4510c0 := by decide +kernel
  have c' : rv (ctxOf u) .rdx = rv (ctxOf s) .r14 + 0x4510c0 := rv_add rdx y (by omega)
  have a' := rv_keep k .rcx (by decide)
  have urip : u.RIP = 0x400df2 := eff.rip
  refine land (.reg .word) urip (by decide) ?_
  show RegFact .word (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem s_e11 : StepOk 0x400e11 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400e11 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P1.row400e11 inv active step at_
  have k : Kept .rcx s u := kept_of_effect eff rfl
  have rcx : (ctxOf u).get .rcx = (ctxOf s).get .rcx + (0x8 : BitVec 8).signExtend 64 :=
    eff.writes
  have fact : Fact (.reg .word) (ctxOf s) := source (by decide) c
  obtain ⟨cb, ac, md, alo⟩ := fact
  have y : ((0x8 : BitVec 8).signExtend 64).toNat = 8 := by decide +kernel
  have a' : rv (ctxOf u) .rcx = rv (ctxOf s) .rcx + 8 := rv_add rcx y (by omega)
  have c' := rv_keep k .rdx (by decide)
  have urip : u.RIP = 0x400e15 := eff.rip
  refine land (.reg .wordAdded) urip (by decide) ?_
  show RegFact .wordAdded (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
  have shift : rv (ctxOf s) .rdx - (rv (ctxOf s) .rcx + 8) = (rv (ctxOf s) .rdx - rv (ctxOf s) .rcx) - 8 := by
    omega
  refine ⟨by omega, by omega, ?_, by omega⟩
  rw [a', c', shift]
  omega

theorem s_e15 : StepOk 0x400e15 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x400e15 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F400980P1.row400e15 inv active step at_
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((ctxOf s).get .rcx - (ctxOf s).get .rdx == 0) :=
    eff.flags.2.2.2.1
  have fact : Fact (.reg .wordAdded) (ctxOf s) := source (by decide) c
  obtain ⟨cb, ac, md, alo⟩ := fact
  have urip : u.RIP = 0x400e18 := eff.rip
  refine land (.jcc 5 (some .word) none) urip (by decide) ⟨fun tk => ?_, fun _ => trivial⟩
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := (taken5 _).mp tk
  rw [zf, beq_eq_false_iff_ne, ne_eq, sub_eq_zero_iff] at z
  have ne : rv (ctxOf s) .rcx ≠ rv (ctxOf s) .rdx := fun eq => z (BitVec.eq_of_toNat_eq eq)
  show RegFact .word (rv (ctxOf u) .rcx) (rv (ctxOf u) .rdx) (rv (ctxOf u) .r14)
  rw [rv_keep k .rcx (by decide), rv_keep k .rdx (by decide)]
  exact ⟨cb, by omega, md, alo⟩

set_option maxHeartbeats 2000000 in
theorem allStepsExcept : ∀ a ∈ srcNat, if a = 0x400dca then True else StepOk a := by
  simp +decide only [srcNat, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, ↓reduceIte, true_and]
  exact ⟨s_dcd, s_dd4,
    jccStep (.jcc8 4 0x0b) 0x400dd8 4 (some .words) (some .tail),
    keepStep F400980P1.row400dda 0x400dda 0x400ddd .tail,
    s_ddd, s_de0,
    jccStep (.jcc8 5 0xf5) 0x400de3 5 (some .tail) (some .words),
    s_de5,
    jccStep (.jcc8 2 0x2f) 0x400de9 2 none (some .wordsLea),
    s_deb,
    keepStep F400980P1.row400df2 0x400df2 0x400df5 .word,
    keepStep F400980P1.row400df5 0x400df5 0x400df9 .word,
    keepStep F400980P1.row400df9 0x400df9 0x400dfd .word,
    keepStep F400980P1.row400dfd 0x400dfd 0x400e01 .word,
    keepStep F400980P1.row400e01 0x400e01 0x400e05 .word,
    keepStep F400980P1.row400e05 0x400e05 0x400e09 .word,
    keepStep F400980P1.row400e09 0x400e09 0x400e0d .word,
    keepStep F400980P1.row400e0d 0x400e0d 0x400e11 .word,
    s_e11, s_e15,
    jccStep (.jcc8 5 0xd8) 0x400e18 5 (some .word) none⟩

/-- One step from a source of the wipe, with the bound on `r14` only at the wipe's first
instruction. -/
theorem allStepsAt {a : Nat} (mem : a ∈ srcNat) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat = a)
    (c : Clause a (ctxOf s)) (len : a = 0x400dca → (s.regValue .r14).toNat ≤ 0x100010) :
    Clause u.RIP.toNat (ctxOf u) := by
  by_cases eq : a = 0x400dca
  · exact s_dca_at inv active step (pc.trans eq) (len eq)
  · have ordinary := allStepsExcept a mem
    rw [ite_eq_right eq] at ordinary
    exact ordinary inv active step pc c

theorem allSteps (len : BodyLength) : ∀ a ∈ srcNat, StepOk a := by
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

/-- The body wipe's invariant at every reached state. -/
theorem inv_of (p : Premises) (len : BodyLength) {h s w} (inv : Invariant installed h s w) :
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

/-- PID 1's own store at `a` keeps the model descriptor. -/
def StoreOk (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = a →
    Engine.step P s (.run i) = .next u es →
    ∀ x, 0x5510dc ≤ x → x < 0x5510e0 → Control.gateByte u x = Control.gateByte s x

/-- PID 1's own store at `a`, under the clause at `a`, keeps the model descriptor. -/
def StoreOkC (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = a →
    Clause a (ctxOf s) → Engine.step P s (.run i) = .next u es →
    ∀ x, 0x5510dc ≤ x → x < 0x5510e0 → Control.gateByte u x = Control.gateByte s x

theorem wipeStoreC {a k : BitVec 64}
    (spec : WriteSpec a (.regDisp 1 k 1)) (sh : RegShape) (kn : Nat)
    (far : ∀ A C R, RegFact sh A C R → A + kn < 0x5510dc)
    (look : shapeTable.lookup a.toNat = some (.reg sh) := by decide)
    (kv : k.toNat = kn := by rfl) : StoreOkC a.toNat := by
  intro h s w i u es inv active pc c step x lo hi
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have fact : Fact (.reg sh) (ctxOf s) := source look c
  have below := far _ _ _ fact
  refine (spec inv active at_ step).1 x ?_
  rintro ⟨j, jlt, eq⟩
  obtain rfl : j = 0 := by omega
  have g : (gpr64 s 1).toNat = rv (ctxOf s) .rcx := rfl
  have z : (BitVec.ofNat 64 0 : BitVec 64).toNat = 0 := rfl
  have addr : (gpr64 s 1 + k + BitVec.ofNat 64 0).toNat = rv (ctxOf s) .rcx + kn := by
    rw [BitVec.toNat_add, BitVec.toNat_add, kv, g, z, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [addr] at eq
  omega

theorem tailFar : ∀ A C R, RegFact .tail A C R → A + 0 < 0x5510dc := by
  intro A C R fact
  obtain ⟨rb, c1, sum, _⟩ := fact
  omega

theorem wordFar (kn : Nat) (le : kn ≤ 7) : ∀ A C R, RegFact .word A C R → A + kn < 0x5510dc := by
  intro A C R fact
  obtain ⟨cb, ac, _, _⟩ := fact
  omega

def wipeStores : List Nat :=
  [0x400dda, 0x400df2, 0x400df5, 0x400df9, 0x400dfd, 0x400e01, 0x400e05, 0x400e09, 0x400e0d]

set_option maxHeartbeats 2000000 in
theorem wipe_okC : ∀ a ∈ wipeStores, StoreOkC a := by
  simp only [wipeStores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨wipeStoreC W400980P1.write400dda .tail 0 tailFar,
    wipeStoreC W400980P1.write400df2 .word 0 (wordFar 0 (by decide)),
    wipeStoreC W400980P1.write400df5 .word 1 (wordFar 1 (by decide)),
    wipeStoreC W400980P1.write400df9 .word 2 (wordFar 2 (by decide)),
    wipeStoreC W400980P1.write400dfd .word 3 (wordFar 3 (by decide)),
    wipeStoreC W400980P1.write400e01 .word 4 (wordFar 4 (by decide)),
    wipeStoreC W400980P1.write400e05 .word 5 (wordFar 5 (by decide)),
    wipeStoreC W400980P1.write400e09 .word 6 (wordFar 6 (by decide)),
    wipeStoreC W400980P1.write400e0d .word 7 (wordFar 7 (by decide))⟩

theorem wipe_ok (p : Premises) (len : BodyLength) : ∀ a ∈ wipeStores, StoreOk a := by
  intro a mem h s w i u es inv active pc step
  have c : Clause a (ctxOf s) := by
    rw [← pc]
    exact inv_of p len inv (ctxOf s) (Control.activeContext active.1 active.2)
  exact wipe_okC a mem inv active pc c step

/-! ### The REP STOS stores -/

/-- A REP STOS of the release image writes inside its fixed region, which lies below the model
descriptor or above it. -/
theorem repStore {a : BitVec 64} {width : Nat} (spec : WriteSpec a (.rep width))
    (fixed : a.toNat = ReleasePC.recordStos ∨ ∃ site : ByteScrub, a = site.pc)
    (apart : ∀ start count byte (ctx : Ctx), ctx.RIP = a →
      StosRegion [] ctx start count byte → start + count ≤ 0x5510dc ∨ 0x5510e0 ≤ start)
    (rest : ∀ ctx : Ctx, ctx.RIP = a → 1 ≤ rv ctx .rcx → width ≤ stosRemaining ctx)
    (stos : a.toNat ∈ ReleasePC.stos := by decide) :
    StoreOk a.toNat := by
  intro h s w i u es inv active pc step x lo hi
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have found := Control.activeContext active.1 active.2
  obtain ⟨start, count, byte, prog⟩ :=
    inv.endpoint.refined.machine.scrub.stos _ found (by change s.RIP.toNat ∈ _; rw [pc]; exact stos)
  have ripc : (ctxOf s).RIP = a := at_
  have region : StosRegion [] (ctxOf s) start count byte := by
    rcases prog.region with rec | site | mem
    · exact .inl rec
    · exact .inr (.inl site)
    · exfalso
      have m := mem.1
      rw [show (ctxOf s).RIP.toNat = a.toNat from congrArg BitVec.toNat ripc] at m
      rcases fixed with r | ⟨site, rfl⟩
      · rw [r] at m; exact absurd m (by decide)
      · cases site <;> exact absurd m (by decide)
  have side := apart start count byte (ctxOf s) ripc region
  have lower : start ≤ rv (ctxOf s) .rdi := prog.lower
  have remaining : rv (ctxOf s) .rdi + stosRemaining (ctxOf s) = start + count := prog.remaining
  have noWrap : start + count < 2 ^ 64 := prog.noWrap
  refine (spec inv active at_ step).1 x ?_
  rintro ⟨nonzero, j, jlt, eq⟩
  have pos : 1 ≤ rv (ctxOf s) .rcx := by
    have ne : (ctxOf s).get .rcx ≠ 0 := nonzero
    rcases Nat.eq_zero_or_pos (rv (ctxOf s) .rcx) with z | p
    · exact absurd (eq_zero_iff.mpr z) ne
    · exact p
  have wr := rest (ctxOf s) ripc pos
  have small : rv (ctxOf s) .rdi + j < 0x10000000000000000 := by omega
  have addr : (s.regValue .rdi + BitVec.ofNat 64 j).toNat = rv (ctxOf s) .rdi + j := by
    have jv : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, jv]
    exact Nat.mod_eq_of_lt small
  rw [addr] at eq
  omega

theorem rest_record : ∀ ctx : Ctx, ctx.RIP = 0x40003b → 1 ≤ rv ctx .rcx →
    8 ≤ stosRemaining ctx := by
  intro ctx rip pos
  have e : stosRemaining ctx = 8 * rv ctx .rcx := by
    unfold stosRemaining
    rw [rip]
    rfl
  omega

theorem rest_byte (site : ByteScrub) : ∀ ctx : Ctx, ctx.RIP = site.pc → 1 ≤ rv ctx .rcx →
    1 ≤ stosRemaining ctx := by
  intro ctx rip pos
  have e : stosRemaining ctx = rv ctx .rcx := by
    unfold stosRemaining
    rw [rip]
    cases site <;> rfl
  omega

theorem apart_record : ∀ start count byte (ctx : Ctx), ctx.RIP = 0x40003b →
    StosRegion [] ctx start count byte → start + count ≤ 0x5510dc ∨ 0x5510e0 ≤ start := by
  intro start count byte ctx rip region
  rcases region with ⟨_, st, ct, _⟩ | ⟨site, sp, st, ct, _⟩ | ⟨mem, _⟩
  · left; omega
  · cases site <;> simp [ByteScrub.pc] at sp <;> rw [rip] at sp <;> exact absurd sp (by decide)
  · rw [rip] at mem; exact absurd mem (by decide)

theorem apart_byte (site0 : ByteScrub) (image : site0 ≠ .terminal) :
    ∀ start count byte (ctx : Ctx), ctx.RIP = site0.pc →
    StosRegion [] ctx start count byte → start + count ≤ 0x5510dc ∨ 0x5510e0 ≤ start := by
  intro start count byte ctx rip region
  rcases region with ⟨r, _⟩ | ⟨site, sp, st, ct, _⟩ | ⟨mem, _⟩
  · rw [rip] at r; cases site0 <;> simp [ByteScrub.pc, ReleasePC.recordStos] at r
  · rw [rip] at sp
    have same : site = site0 := by
      cases site <;> cases site0 <;> first | rfl | (simp [ByteScrub.pc] at sp)
    subst same
    subst st ct
    cases site <;> simp [ByteScrub.dst, ByteScrub.count] at image ⊢
  · rw [rip] at mem; cases site0 <;> exact absurd mem (by decide)

def repStores : List Nat := [0x40003b, 0x40005a, 0x40006d, 0x400080]

theorem rep_ok : ∀ a ∈ repStores, StoreOk a := by
  simp only [repStores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨repStore SpecialRows.w40003b (.inl rfl) apart_record rest_record,
    repStore SpecialRows.w40005a (.inr ⟨.p256, rfl⟩) (apart_byte .p256 (by decide))
      (rest_byte .p256),
    repStore SpecialRows.w40006d (.inr ⟨.hkdf, rfl⟩) (apart_byte .hkdf (by decide))
      (rest_byte .hkdf),
    repStore SpecialRows.w400080 (.inr ⟨.aes, rfl⟩) (apart_byte .aes (by decide))
      (rest_byte .aes)⟩

/-! ### Assembly -/

/-- `WeightsTailKeeps` from the walk's main-proof premises, the bound on `r14` at main's body wipe
and the `gate_phase` stores. -/
theorem weightsTailKeeps_of (p : Premises) (len : BodyLength) (phase : PhaseStoresKeep) :
    WeightsTailKeeps := by
  intro h s w i u es inv active site mem step
  have split : s.RIP.toNat ∈ phaseStores ∨ s.RIP.toNat ∈ repStores ∨
      s.RIP.toNat ∈ wipeStores := by
    simp only [weightsTailStores, phaseStores, repStores, wipeStores, List.mem_cons,
      List.not_mem_nil, or_false] at mem ⊢
    omega
  rcases split with ph | rep | wipe
  · exact phase inv active site ph step
  · exact rep_ok _ rep inv active rfl step
  · exact wipe_ok p len _ wipe inv active rfl step

end ProvableZdr.Gate.Proof.Pid1Entries.Tail
