import ProvableZdr.Gate.Proof.Sub.Pid1Entries.TailKeeps
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P00
import ProvableZdr.Gate.Census.Rows.F4011a0P00

/-! # The exit wipe of `gate_phase` keeps the model descriptor (`PhaseStoresKeep`)

When the WEIGHTS decrypt fails, `gate_phase`'s exit arm (`0x40133a .. 0x4013f8`) zeroes the
`rcx` bytes of the receive buffer `0x4510c0` it decrypted in place: a byte loop up to a multiple
of 8 (`0x4013c0`), then strides of 8 (`0x4013d0 .. 0x4013eb`). The arm checks
`16 ≤ rcx ≤ 0x100010` first (`0x40133a`, `0x401363`), so every store lands below
`0x4510c0 + 0x100010 = 0x5510d0`, under the model descriptor `0x5510dc .. 0x5510df`.

Two register walks of the shape of `TailKeeps.lean`, over one table each:
* `preTable` (`0x401341 .. 0x401398`): the checked length goes `rcx → r9 → r15`, and
  `r14 = rbx + 0x3080 = 0x4510c0`. `rbx` is the record pointer `0x44e040` on the arm
  (`RbxExit`, from the kept-since rows of `PhaseRows.lean`).
* `postTable` (`0x4013a0 .. 0x4013f6`): the wipe itself. Its entry `0x40139d` is the continuation
  of the AES-GCM open call `0x401398`; `r14` and `r15` there are those at the call (`AtCont`, from
  the row `rowT` of `PhaseRows.lean`, given the first walk's fact at the call).

The walk lemma `inv_of` is `TailKeeps.inv_of` over a table, with `into_crypto` (a variant of
`into_gen` whose targets need not lie below `gate_phase`: none is the return PC of a crypto
call). The chunk index store `0x403216` is `Tail.StoreOk 0x403216`, also from `PhaseRows.lean`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Wipe
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Tail (Ctx ctxOf rv rv_keep rv_add rv_sub_one toNat_and_seven eq_zero_iff sub_eq_zero_iff
  taken2 taken4 taken5 effectAt mem_of_lookup toNat_add_two)

/-! ### Statements -/

/-- Fact of `PhaseRows.lean` (`Phase.rbxExit`): on the exit arm `rbx` is the record pointer. -/
def RbxExit : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    0x40133a ≤ s.RIP.toNat → s.RIP.toNat ≤ 0x4013a2 → s.regValue .rbx = 0x44e040

/-- The registers the wipe reads, at the AES-GCM open call `0x401398`. -/
def AtCall : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401398 →
    s.regValue .r14 = 0x4510c0 ∧ 16 ≤ (s.regValue .r15).toNat ∧
      (s.regValue .r15).toNat ≤ 0x100010

/-- The same registers at the call's continuation `0x40139d` (`Phase.atCont_of`). -/
def AtCont : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40139d →
    s.regValue .r14 = 0x4510c0 ∧ 16 ≤ (s.regValue .r15).toNat ∧
      (s.regValue .r15).toNat ≤ 0x100010

/-! ### Facts -/

/-- The register values the facts read. -/
structure Vals where
  a : Nat
  d : Nat
  r : Nat
  c : Nat
  f : Nat
  n : Nat

/-- `rax`, `rdx`, `r14`, `rcx`, `r15`, `r9`. -/
def vals (ctx : Ctx) : Vals :=
  ⟨rv ctx .rax, rv ctx .rdx, rv ctx .r14, rv ctx .rcx, rv ctx .r15, rv ctx .r9⟩

inductive RegShape
  | lt | ok | okR | nine | fifteen | entry | dset | aset | tail0 | tail | tailInc | words | word
  | wordAdded
  deriving DecidableEq

def RegFact : RegShape → Vals → Prop
  | .lt, v => v.c < 0x100011
  | .ok, v => 16 ≤ v.c ∧ v.c < 0x100011
  | .okR, v => 16 ≤ v.c ∧ v.c < 0x100011 ∧ v.r = 0x4510c0
  | .nine, v => 16 ≤ v.n ∧ v.n < 0x100011 ∧ v.r = 0x4510c0
  | .fifteen, v => 16 ≤ v.f ∧ v.f < 0x100011 ∧ v.r = 0x4510c0
  | .entry, v => 16 ≤ v.f ∧ v.f < 0x100011 ∧ v.r = 0x4510c0 ∧ v.c = v.f
  | .dset, v => 16 ≤ v.c ∧ v.c < 0x100011 ∧ v.r = 0x4510c0 ∧ v.d = v.c
  | .aset, v => 16 ≤ v.c ∧ v.c < 0x100011 ∧ v.r = 0x4510c0 ∧ v.d = v.c ∧ v.a = 0x4510c0
  | .tail0, v => 16 ≤ v.c ∧ v.c < 0x100011 ∧ v.r = 0x4510c0 ∧ v.d = v.c % 8 ∧ 1 ≤ v.d
  | .tail, v => 16 ≤ v.c ∧ v.c < 0x100011 ∧ v.r = 0x4510c0 ∧ 1 ≤ v.d ∧ v.a + v.d = 0x4510c0 + v.c % 8 ∧ 0x4510c0 ≤ v.a
  | .tailInc, v =>
      16 ≤ v.c ∧ v.c < 0x100011 ∧ v.r = 0x4510c0 ∧ 1 ≤ v.d ∧ v.a + v.d = 0x4510c0 + v.c % 8 + 1 ∧ 0x4510c0 < v.a
  | .words, v => 16 ≤ v.c ∧ v.c < 0x100011 ∧ v.r = 0x4510c0 ∧ v.a = 0x4510c0 + v.c % 8
  | .word, v => v.r ≤ 0x5510d0 ∧ v.a + 8 ≤ v.r ∧ (v.r - v.a) % 8 = 0 ∧ 0x4510c0 ≤ v.a
  | .wordAdded, v => v.r ≤ 0x5510d0 ∧ v.a ≤ v.r ∧ (v.r - v.a) % 8 = 0 ∧ 0x4510c0 ≤ v.a

inductive Shape
  | reg (sh : RegShape)
  | jcc (cc : BitVec 4) (taken fall : Option RegShape)
  deriving DecidableEq

def OptFact : Option RegShape → Ctx → Prop
  | none, _ => True
  | some sh, ctx => RegFact sh (vals ctx)

def Fact : Shape → Ctx → Prop
  | .reg sh, ctx => OptFact (some sh) ctx
  | .jcc cc t f, ctx => (Taken cc ctx → OptFact t ctx) ∧ (¬ Taken cc ctx → OptFact f ctx)

abbrev Table := List (Nat × Shape)

def Clause (tbl : Table) (pc : Nat) (ctx : Ctx) : Prop :=
  match tbl.lookup pc with
  | none => True
  | some sh => Fact sh ctx

def Inv (tbl : Table) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → Clause tbl ctx.RIP.toNat ctx

def StepOk (tbl : Table) (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
    Clause tbl a (ctxOf s) → Clause tbl u.RIP.toNat (ctxOf u)

/-! ### The tables -/

def preTable : Table := [
  (0x401341, .jcc 3 none (some .lt)), (0x401347, .reg .lt), (0x40134d, .reg .lt),
  (0x401350, .reg .lt), (0x40135b, .reg .lt), (0x401363, .reg .lt),
  (0x401367, .jcc 2 none (some .ok)), (0x40136d, .reg .ok), (0x401374, .reg .okR),
  (0x40137b, .reg .okR), (0x401383, .reg .okR), (0x401386, .reg .nine), (0x40138b, .reg .nine),
  (0x401392, .reg .nine), (0x401395, .reg .nine), (0x401398, .reg .fifteen)]

def preSrc : List Nat :=
  [0x40133a, 0x401341, 0x401347, 0x40134d, 0x401350, 0x40135b, 0x401363, 0x401367, 0x40136d,
   0x401374, 0x40137b, 0x401383, 0x401386, 0x40138b, 0x401392, 0x401395]

def postTable : Table := [
  (0x4013a0, .reg .entry), (0x4013a2, .jcc 4 none (some .entry)), (0x4013a8, .reg .entry),
  (0x4013ab, .reg .dset), (0x4013ae, .reg .aset), (0x4013b2, .jcc 4 (some .words) (some .tail0)),
  (0x4013b4, .reg .tail0), (0x4013b7, .reg .tail), (0x4013c0, .reg .tail), (0x4013c3, .reg .tail),
  (0x4013c6, .reg .tailInc), (0x4013c9, .jcc 5 (some .tail) (some .words)),
  (0x4013cb, .reg .words), (0x4013ce, .reg .word), (0x4013d0, .reg .word),
  (0x4013d3, .reg .word), (0x4013d7, .reg .word), (0x4013db, .reg .word), (0x4013df, .reg .word),
  (0x4013e3, .reg .word), (0x4013e7, .reg .word), (0x4013eb, .reg .word), (0x4013ef, .reg .word),
  (0x4013f3, .reg .wordAdded), (0x4013f6, .jcc 5 (some .word) none)]

def postSrc : List Nat :=
  [0x40139d, 0x4013a0, 0x4013a2, 0x4013a8, 0x4013ab, 0x4013ae, 0x4013b2, 0x4013b4, 0x4013b7,
   0x4013c0, 0x4013c3, 0x4013c6, 0x4013c9, 0x4013cb, 0x4013ce, 0x4013d0, 0x4013d3, 0x4013d7,
   0x4013db, 0x4013df, 0x4013e3, 0x4013e7, 0x4013eb, 0x4013ef, 0x4013f3, 0x4013f6]

/-! ### One instruction -/

theorem taken3 (ctx : Ctx) : Taken 3 ctx ↔ (StatusFlags.ofRFLAGS ctx.RFLAGS).CF = false := by
  change (!(StatusFlags.ofRFLAGS ctx.RFLAGS).CF) = true ↔ _
  simp

theorem source {tbl : Table} {ctx : Ctx} {a : Nat} {sh : Shape} (look : tbl.lookup a = some sh)
    (c : Clause tbl a ctx) : Fact sh ctx := by
  unfold Clause at c
  rw [look] at c
  exact c

theorem sourceReg {tbl : Table} {ctx : Ctx} {a : Nat} (sh : RegShape)
    (look : tbl.lookup a = some (.reg sh)) (c : Clause tbl a ctx) : RegFact sh (vals ctx) :=
  source look c

theorem land {tbl : Table} {u : KernelState} {next : BitVec 64} (sh : Shape) (rip : u.RIP = next)
    (look : tbl.lookup next.toNat = some sh) (fact : Fact sh (ctxOf u)) :
    Clause tbl u.RIP.toNat (ctxOf u) := by
  unfold Clause
  rw [rip, look]
  exact fact

/-- An instruction that writes at most the register `d` moves the facts by `move`. -/
theorem moveStep (tbl : Table) (row : GateEffectSite) (a : Nat) (next : BitVec 64)
    (sh : RegShape) (sh' : Shape) (d : X86.Syntax.Reg)
    (move : ∀ s u : Ctx, (∀ r, r ≠ d → rv u r = rv s r) → RegFact sh (vals s) → Fact sh' u)
    (rowpc : row.pc.toNat = a := by rfl)
    (look : tbl.lookup a = some (.reg sh) := by decide)
    (lookN : tbl.lookup next.toNat = some sh' := by decide)
    (rip : ∀ st, (row.effect st).rip = next := by intro _; rfl)
    (only : ∀ st, writesOnly (row.effect st).components d = true := by intro _; rfl) :
    StepOk tbl a := by
  intro h s w i u es inv active step pc c
  have eff := effectAt row inv active step (BitVec.eq_of_toNat_eq (pc.trans rowpc.symm))
  have k : Kept d s u := kept_of_effect eff (only _)
  refine land sh' (eff.rip.trans (rip _)) lookN ?_
  exact move _ _ (fun r ne => rv_keep k r ne) (source look c)

/-- The facts read none of `d`. -/
theorem vals_keep {s u : Ctx} {d : X86.Syntax.Reg}
    (out : d ∉ [.rax, .rdx, .r14, .rcx, .r15, .r9]) (e : ∀ r, r ≠ d → rv u r = rv s r) :
    vals u = vals s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := out
  unfold vals
  rw [e .rax (Ne.symm n0), e .rdx (Ne.symm n1), e .r14 (Ne.symm n2), e .rcx (Ne.symm n3),
    e .r15 (Ne.symm n4), e .r9 (Ne.symm n5)]

/-- An instruction that writes no register the facts read keeps its shape. -/
theorem keepStep (tbl : Table) (row : GateEffectSite) (a : Nat) (next : BitVec 64)
    (sh : RegShape) (d : X86.Syntax.Reg := .rbx)
    (out : d ∉ [.rax, .rdx, .r14, .rcx, .r15, .r9] := by decide)
    (rowpc : row.pc.toNat = a := by rfl)
    (look : tbl.lookup a = some (.reg sh) := by decide)
    (lookN : tbl.lookup next.toNat = some (.reg sh) := by decide)
    (rip : ∀ st, (row.effect st).rip = next := by intro _; rfl)
    (only : ∀ st, writesOnly (row.effect st).components d = true := by intro _; rfl) :
    StepOk tbl a :=
  moveStep tbl row a next sh (.reg sh) d
    (fun s u e fact => by
      show RegFact sh (vals u)
      rw [vals_keep out e]
      exact fact) rowpc look lookN rip only

theorem jccStep (tbl : Table) (f : JumpForm) (a : BitVec 64) (cc : BitVec 4)
    (t fl : Option RegShape)
    (look : tbl.lookup a.toNat = some (.jcc cc t fl) := by decide)
    (form : (∃ d, f = .jcc8 cc d) ∨ (∃ d, f = .jcc32 cc d) := by
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩)
    (checked : f.check a = true := by decide +kernel)
    (lookT : tbl.lookup (f.target a).toNat = t.map Shape.reg := by decide)
    (lookF : tbl.lookup (BitVec.add a (BitVec.ofNat 64 f.length)).toNat =
      fl.map Shape.reg := by decide)
    (range : 0x400000 ≤ a.toNat ∧ a.toNat < 0x407000 := by decide) : StepOk tbl a.toNat := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have lo : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 := by rw [at_]; exact range
  obtain ⟨_, _, gpr, target⟩ := Receive.jumpForm_step_exact f inv.endpoint.refined.machine active
    lo.1 lo.2 (by rw [at_]; exact checked) step
  have e : ∀ r, rv (ctxOf u) r = rv (ctxOf s) r := fun r => by
    show (u.regValue r).toNat = (s.regValue r).toNat
    unfold X86.State.regValue
    simp only [gpr]
  have ev : vals (ctxOf u) = vals (ctxOf s) := by
    unfold vals
    rw [e, e, e, e, e, e]
  have rip : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then f.target s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 f.length) := by
    rcases form with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> exact target
  have move : ∀ (o : Option RegShape) (x : BitVec 64), u.RIP = x →
      tbl.lookup x.toNat = o.map Shape.reg → OptFact o (ctxOf s) →
      Clause tbl u.RIP.toNat (ctxOf u) := by
    intro o x ux lk fact
    unfold Clause
    rw [ux, lk]
    cases o with
    | none => trivial
    | some sh =>
      show RegFact sh (vals (ctxOf u))
      rw [ev]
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

/-! ### The checks before the call -/

theorem s_33a : StepOk preTable 0x40133a := by
  intro h s w i u es inv active step pc _
  have at_ : s.RIP = 0x40133a := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row40133a inv active step at_
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
      decide (((ctxOf s).get .rcx).toNat < ((0x100011 : BitVec 32).signExtend 64).toNat) :=
    eff.flags.1
  have urip : u.RIP = 0x401341 := eff.rip
  refine land (.jcc 3 none (some .lt)) urip (by decide) ⟨fun _ => trivial, fun nt => ?_⟩
  have c1 : (StatusFlags.ofRFLAGS u.RFLAGS).CF = true := by
    cases e : (StatusFlags.ofRFLAGS u.RFLAGS).CF with
    | true => rfl
    | false => exact absurd ((taken3 _).mpr e) nt
  rw [cf, decide_eq_true_eq] at c1
  have imm : ((0x100011 : BitVec 32).signExtend 64).toNat = 0x100011 := by decide +kernel
  rw [imm] at c1
  show rv (ctxOf u) .rcx < 0x100011
  rw [rv_keep k .rcx (by decide)]
  exact c1

theorem s_363 : StepOk preTable 0x401363 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x401363 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row401363 inv active step at_
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
      decide (((ctxOf s).get .rcx).toNat < ((0x10 : BitVec 8).signExtend 64).toNat) :=
    eff.flags.1
  have fact : rv (ctxOf s) .rcx < 0x100011 := sourceReg (tbl := preTable) .lt (by decide) c
  have urip : u.RIP = 0x401367 := eff.rip
  refine land (.jcc 2 none (some .ok)) urip (by decide) ⟨fun _ => trivial, fun nt => ?_⟩
  have c0 : (StatusFlags.ofRFLAGS u.RFLAGS).CF = false := by
    cases e : (StatusFlags.ofRFLAGS u.RFLAGS).CF with
    | false => rfl
    | true => exact absurd ((taken2 _).mpr e) nt
  rw [cf, decide_eq_false_iff_not] at c0
  have imm : ((0x10 : BitVec 8).signExtend 64).toNat = 0x10 := by decide +kernel
  rw [imm] at c0
  have lo : 16 ≤ rv (ctxOf s) .rcx := Nat.le_of_not_lt c0
  show 16 ≤ rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rcx < 0x100011
  rw [rv_keep k .rcx (by decide)]
  exact ⟨lo, fact⟩

theorem s_36d_at {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat = 0x40136d)
    (c : Clause preTable 0x40136d (ctxOf s))
    (rbx : s.regValue .rbx = 0x44e040) : Clause preTable u.RIP.toNat (ctxOf u) := by
  have at_ : s.RIP = 0x40136d := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row40136d inv active step at_
  have k : Kept .r14 s u := kept_of_effect eff rfl
  have r14 : (ctxOf u).get .r14 = (ctxOf s).get .rbx + (0x3080 : BitVec 32).signExtend 64 :=
    eff.writes
  have rb : (ctxOf s).get .rbx = 0x44e040 := rbx
  have fact : 16 ≤ rv (ctxOf s) .rcx ∧ rv (ctxOf s) .rcx < 0x100011 :=
    sourceReg (tbl := preTable) .ok (by decide) c
  have urip : u.RIP = 0x401374 := eff.rip
  refine land (.reg .okR) urip (by decide) ?_
  show 16 ≤ rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rcx < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0
  rw [rv_keep k .rcx (by decide)]
  refine ⟨fact.1, fact.2, ?_⟩
  unfold rv
  rw [r14, rb]
  decide

theorem s_383 : StepOk preTable 0x401383 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x401383 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row401383 inv active step at_
  have k : Kept .r9 s u := kept_of_effect eff rfl
  have r9 : (ctxOf u).get .r9 = (ctxOf s).get .rcx := eff.writes
  have fact : 16 ≤ rv (ctxOf s) .rcx ∧ rv (ctxOf s) .rcx < 0x100011 ∧ rv (ctxOf s) .r14 = 0x4510c0 :=
    sourceReg (tbl := preTable) .okR (by decide) c
  have urip : u.RIP = 0x401386 := eff.rip
  refine land (.reg .nine) urip (by decide) ?_
  show 16 ≤ rv (ctxOf u) .r9 ∧ rv (ctxOf u) .r9 < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0
  have n : rv (ctxOf u) .r9 = rv (ctxOf s) .rcx := by unfold rv; rw [r9]
  rw [n, rv_keep k .r14 (by decide)]
  exact fact

theorem s_395 : StepOk preTable 0x401395 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x401395 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row401395 inv active step at_
  have k : Kept .r15 s u := kept_of_effect eff rfl
  have r15 : (ctxOf u).get .r15 = (ctxOf s).get .r9 := eff.writes
  have fact : 16 ≤ rv (ctxOf s) .r9 ∧ rv (ctxOf s) .r9 < 0x100011 ∧ rv (ctxOf s) .r14 = 0x4510c0 :=
    sourceReg (tbl := preTable) .nine (by decide) c
  have urip : u.RIP = 0x401398 := eff.rip
  refine land (.reg .fifteen) urip (by decide) ?_
  show 16 ≤ rv (ctxOf u) .r15 ∧ rv (ctxOf u) .r15 < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0
  have f : rv (ctxOf u) .r15 = rv (ctxOf s) .r9 := by unfold rv; rw [r15]
  rw [f, rv_keep k .r14 (by decide)]
  exact fact

/-- Writes `d`, which the shape `.lt` does not read. -/
theorem ltMove (d : X86.Syntax.Reg) (ne : X86.Syntax.Reg.rcx ≠ d) :
    ∀ s u : Ctx, (∀ r, r ≠ d → rv u r = rv s r) → RegFact .lt (vals s) → Fact (.reg .lt) u := by
  intro s u e fact
  show rv u .rcx < 0x100011
  rw [e .rcx ne]
  exact fact

/-- Writes `d`, which the shape `.nine` does not read. -/
theorem nineMove (d : X86.Syntax.Reg) (n9 : X86.Syntax.Reg.r9 ≠ d)
    (n14 : X86.Syntax.Reg.r14 ≠ d) :
    ∀ s u : Ctx, (∀ r, r ≠ d → rv u r = rv s r) → RegFact .nine (vals s) →
      Fact (.reg .nine) u := by
  intro s u e fact
  show 16 ≤ rv u .r9 ∧ rv u .r9 < 0x100011 ∧ rv u .r14 = 0x4510c0
  rw [e .r9 n9, e .r14 n14]
  exact fact

set_option maxHeartbeats 2000000 in
theorem preStepsExcept : ∀ a ∈ preSrc, if a = 0x40136d then True else StepOk preTable a := by
  simp +decide only [preSrc, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, ↓reduceIte, true_and]
  exact ⟨s_33a,
    jccStep preTable (.jcc32 3 0x43de) 0x401341 3 none (some .lt),
    moveStep preTable F4011a0P00.row401347 0x401347 0x40134d .lt (.reg .lt) .rax
      (ltMove .rax (by decide)),
    moveStep preTable F4011a0P00.row40134d 0x40134d 0x401350 .lt (.reg .lt) .rax
      (ltMove .rax (by decide)),
    keepStep preTable F4011a0P00.row401350 0x401350 0x40135b .lt,
    keepStep preTable F4011a0P00.row40135b 0x40135b 0x401363 .lt,
    s_363,
    jccStep preTable (.jcc32 2 0x4470) 0x401367 2 none (some .ok),
    keepStep preTable F4011a0P00.row401374 0x401374 0x40137b .okR .rdi,
    keepStep preTable F4011a0P00.row40137b 0x40137b 0x401383 .okR .rsi,
    s_383,
    moveStep preTable F4011a0P00.row401386 0x401386 0x40138b .nine (.reg .nine) .rcx
      (nineMove .rcx (by decide) (by decide)),
    moveStep preTable F4011a0P00.row40138b 0x40138b 0x401392 .nine (.reg .nine) .rdx
      (nineMove .rdx (by decide) (by decide)),
    keepStep preTable F4011a0P00.row401392 0x401392 0x401395 .nine .r8,
    s_395⟩

theorem preStepsAt {a : Nat} (mem : a ∈ preSrc) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat = a)
    (c : Clause preTable a (ctxOf s)) (rbx : a = 0x40136d → s.regValue .rbx = 0x44e040) :
    Clause preTable u.RIP.toNat (ctxOf u) := by
  by_cases eq : a = 0x40136d
  · rw [eq] at c
    exact s_36d_at inv active step (pc.trans eq) c (rbx eq)
  · have ordinary := preStepsExcept a mem
    rw [ite_eq_right eq] at ordinary
    exact ordinary inv active step pc c

theorem preSteps (rbx : RbxExit) : ∀ a ∈ preSrc, StepOk preTable a := by
  intro a mem h s w i u es inv active step pc c
  apply preStepsAt mem inv active step pc c
  rintro rfl
  exact rbx inv active (by omega) (by omega)

/-! ### The wipe -/

theorem s_39d_at {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat = 0x40139d)
    (_c : Clause postTable 0x40139d (ctxOf s))
    (cont : s.regValue .r14 = 0x4510c0 ∧ 16 ≤ (s.regValue .r15).toNat ∧
      (s.regValue .r15).toNat ≤ 0x100010) :
    Clause postTable u.RIP.toNat (ctxOf u) := by
  have at_ : s.RIP = 0x40139d := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row40139d inv active step at_
  have k : Kept .rcx s u := kept_of_effect eff rfl
  have rcx : (ctxOf u).get .rcx = (ctxOf s).get .r15 := eff.writes
  obtain ⟨r14, lo, hi⟩ := cont
  have urip : u.RIP = 0x4013a0 := eff.rip
  refine land (.reg .entry) urip (by decide) ?_
  show 16 ≤ rv (ctxOf u) .r15 ∧ rv (ctxOf u) .r15 < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0 ∧
    rv (ctxOf u) .rcx = rv (ctxOf u) .r15
  have c' : rv (ctxOf u) .rcx = rv (ctxOf s) .r15 := by unfold rv; rw [rcx]
  rw [c', rv_keep k .r15 (by decide), rv_keep k .r14 (by decide)]
  have r14' : rv (ctxOf s) .r14 = 0x4510c0 := by
    show (s.regValue .r14).toNat = _
    rw [r14]
    rfl
  exact ⟨lo, by show (s.regValue .r15).toNat < _; omega, r14', rfl⟩

theorem s_3a0 : StepOk postTable 0x4013a0 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4013a0 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row4013a0 inv active step at_
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have fact : RegFact .entry (vals (ctxOf s)) := sourceReg (tbl := postTable) .entry (by decide) c
  have urip : u.RIP = 0x4013a2 := eff.rip
  refine land (.jcc 4 none (some .entry)) urip (by decide) ⟨fun _ => trivial, fun _ => ?_⟩
  show RegFact .entry (vals (ctxOf u))
  rw [vals_keep (by decide) (fun r ne => rv_keep k r ne)]
  exact fact

theorem s_3a8 : StepOk postTable 0x4013a8 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4013a8 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row4013a8 inv active step at_
  have k : Kept .rdx s u := kept_of_effect eff rfl
  have rdx : (ctxOf u).get .rdx = (ctxOf s).get .r15 := eff.writes
  obtain ⟨flo, fhi, rb, cf⟩ : RegFact .entry (vals (ctxOf s)) :=
    sourceReg (tbl := postTable) .entry (by decide) c
  have urip : u.RIP = 0x4013ab := eff.rip
  refine land (.reg .dset) urip (by decide) ?_
  show 16 ≤ rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rcx < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0 ∧
    rv (ctxOf u) .rdx = rv (ctxOf u) .rcx
  have d' : rv (ctxOf u) .rdx = rv (ctxOf s) .r15 := by unfold rv; rw [rdx]
  rw [d', rv_keep k .rcx (by decide), rv_keep k .r14 (by decide)]
  simp only [vals] at flo fhi rb cf
  exact ⟨by omega, by omega, rb, by omega⟩

theorem s_3ab : StepOk postTable 0x4013ab := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4013ab := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row4013ab inv active step at_
  have k : Kept .rax s u := kept_of_effect eff rfl
  have rax : (ctxOf u).get .rax = (ctxOf s).get .r14 := eff.writes
  obtain ⟨clo, chi, rb, dc⟩ : RegFact .dset (vals (ctxOf s)) :=
    sourceReg (tbl := postTable) .dset (by decide) c
  have urip : u.RIP = 0x4013ae := eff.rip
  refine land (.reg .aset) urip (by decide) ?_
  show 16 ≤ rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rcx < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0 ∧
    rv (ctxOf u) .rdx = rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rax = 0x4510c0
  have a' : rv (ctxOf u) .rax = rv (ctxOf s) .r14 := by unfold rv; rw [rax]
  rw [a', rv_keep k .rcx (by decide), rv_keep k .r14 (by decide), rv_keep k .rdx (by decide)]
  simp only [vals] at clo chi rb dc
  exact ⟨clo, chi, rb, dc, rb⟩

theorem s_3ae : StepOk postTable 0x4013ae := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4013ae := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row4013ae inv active step at_
  have k : Kept .rdx s u := kept_of_effect eff rfl
  have rdx : (ctxOf u).get .rdx = (ctxOf s).get .rdx &&& (7 : BitVec 8).signExtend 64 :=
    eff.writes
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rdx &&& (7 : BitVec 8).signExtend 64 == 0) := eff.flags.2.2.2.1
  have seven : (7 : BitVec 8).signExtend 64 = 7 := rfl
  have d' : rv (ctxOf u) .rdx = rv (ctxOf s) .rdx % 8 := by
    unfold rv
    rw [rdx, seven, toNat_and_seven]
  have zero : Taken 4 (ctxOf u) ↔ rv (ctxOf u) .rdx = 0 := by
    rw [taken4]
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true ↔ _
    rw [zf, beq_iff_eq, ← rdx]
    exact eq_zero_iff
  obtain ⟨clo, chi, rb, dc, ab⟩ : RegFact .aset (vals (ctxOf s)) :=
    sourceReg (tbl := postTable) .aset (by decide) c
  simp only [vals] at clo chi rb dc ab
  have a' := rv_keep k .rax (by decide)
  have c' := rv_keep k .rcx (by decide)
  have r' := rv_keep k .r14 (by decide)
  have urip : u.RIP = 0x4013b2 := eff.rip
  refine land (.jcc 4 (some .words) (some .tail0)) urip (by decide)
    ⟨fun tk => ?_, fun nt => ?_⟩
  · have z := zero.mp tk
    show 16 ≤ rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rcx < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0 ∧
      rv (ctxOf u) .rax = 0x4510c0 + rv (ctxOf u) .rcx % 8
    rw [a', c', r']
    exact ⟨clo, chi, rb, by omega⟩
  · have z : rv (ctxOf u) .rdx ≠ 0 := fun e => nt (zero.mpr e)
    show 16 ≤ rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rcx < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0 ∧
      rv (ctxOf u) .rdx = rv (ctxOf u) .rcx % 8 ∧ 1 ≤ rv (ctxOf u) .rdx
    rw [c', r']
    exact ⟨clo, chi, rb, by omega, by omega⟩

theorem s_3b4 : StepOk postTable 0x4013b4 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4013b4 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row4013b4 inv active step at_
  have k : Kept .rax s u := kept_of_effect eff rfl
  have rax : (ctxOf u).get .rax = (ctxOf s).get .r14 := eff.writes
  obtain ⟨clo, chi, rb, dc, d1⟩ : RegFact .tail0 (vals (ctxOf s)) :=
    sourceReg (tbl := postTable) .tail0 (by decide) c
  simp only [vals] at clo chi rb dc d1
  have urip : u.RIP = 0x4013b7 := eff.rip
  refine land (.reg .tail) urip (by decide) ?_
  show 16 ≤ rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rcx < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0 ∧
    1 ≤ rv (ctxOf u) .rdx ∧ rv (ctxOf u) .rax + rv (ctxOf u) .rdx = 0x4510c0 + rv (ctxOf u) .rcx % 8 ∧
    0x4510c0 ≤ rv (ctxOf u) .rax
  have a' : rv (ctxOf u) .rax = rv (ctxOf s) .r14 := by unfold rv; rw [rax]
  rw [a', rv_keep k .rcx (by decide), rv_keep k .r14 (by decide), rv_keep k .rdx (by decide)]
  exact ⟨clo, chi, rb, d1, by omega, by omega⟩

theorem s_3c3 : StepOk postTable 0x4013c3 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4013c3 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row4013c3 inv active step at_
  have k : Kept .rax s u := kept_of_effect eff rfl
  have rax : (ctxOf u).get .rax = (ctxOf s).get .rax + 1 := eff.writes
  obtain ⟨clo, chi, rb, d1, sum, alo⟩ : RegFact .tail (vals (ctxOf s)) :=
    sourceReg (tbl := postTable) .tail (by decide) c
  simp only [vals] at clo chi rb d1 sum alo
  have a' : rv (ctxOf u) .rax = rv (ctxOf s) .rax + 1 := rv_add rax rfl (by omega)
  have urip : u.RIP = 0x4013c6 := eff.rip
  refine land (.reg .tailInc) urip (by decide) ?_
  show 16 ≤ rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rcx < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0 ∧
    1 ≤ rv (ctxOf u) .rdx ∧
    rv (ctxOf u) .rax + rv (ctxOf u) .rdx = 0x4510c0 + rv (ctxOf u) .rcx % 8 + 1 ∧
    0x4510c0 < rv (ctxOf u) .rax
  rw [a', rv_keep k .rcx (by decide), rv_keep k .r14 (by decide), rv_keep k .rdx (by decide)]
  exact ⟨clo, chi, rb, d1, by omega, by omega⟩

theorem s_3c6 : StepOk postTable 0x4013c6 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4013c6 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row4013c6 inv active step at_
  have k : Kept .rdx s u := kept_of_effect eff rfl
  have rdx : (ctxOf u).get .rdx = (ctxOf s).get .rdx - 1 := eff.writes
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((ctxOf s).get .rdx - 1 == 0) :=
    eff.flags.2.2.2.1
  obtain ⟨clo, chi, rb, d1, sum, alo⟩ : RegFact .tailInc (vals (ctxOf s)) :=
    sourceReg (tbl := postTable) .tailInc (by decide) c
  simp only [vals] at clo chi rb d1 sum alo
  have d' : rv (ctxOf u) .rdx = rv (ctxOf s) .rdx - 1 := rv_sub_one rdx d1
  have a' := rv_keep k .rax (by decide)
  have c' := rv_keep k .rcx (by decide)
  have r' := rv_keep k .r14 (by decide)
  have zero : Taken 5 (ctxOf u) ↔ rv (ctxOf u) .rdx ≠ 0 := by
    rw [taken5]
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false ↔ _
    rw [zf, beq_eq_false_iff_ne, ← rdx, ne_eq, ne_eq, eq_zero_iff]
  have urip : u.RIP = 0x4013c9 := eff.rip
  refine land (.jcc 5 (some .tail) (some .words)) urip (by decide)
    ⟨fun tk => ?_, fun nt => ?_⟩
  · have z := zero.mp tk
    show 16 ≤ rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rcx < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0 ∧
      1 ≤ rv (ctxOf u) .rdx ∧
      rv (ctxOf u) .rax + rv (ctxOf u) .rdx = 0x4510c0 + rv (ctxOf u) .rcx % 8 ∧ 0x4510c0 ≤ rv (ctxOf u) .rax
    rw [a', c', r']
    exact ⟨clo, chi, rb, by omega, by omega, by omega⟩
  · have z : rv (ctxOf u) .rdx = 0 := Classical.byContradiction fun ne => nt (zero.mpr ne)
    show 16 ≤ rv (ctxOf u) .rcx ∧ rv (ctxOf u) .rcx < 0x100011 ∧ rv (ctxOf u) .r14 = 0x4510c0 ∧
      rv (ctxOf u) .rax = 0x4510c0 + rv (ctxOf u) .rcx % 8
    rw [a', c', r']
    exact ⟨clo, chi, rb, by omega⟩

theorem s_3cb : StepOk postTable 0x4013cb := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4013cb := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row4013cb inv active step at_
  have k : Kept .r14 s u := kept_of_effect eff rfl
  have r14 : (ctxOf u).get .r14 = (ctxOf s).get .r14 + (ctxOf s).get .rcx := eff.writes
  obtain ⟨clo, chi, rb, aw⟩ : RegFact .words (vals (ctxOf s)) :=
    sourceReg (tbl := postTable) .words (by decide) c
  simp only [vals] at clo chi rb aw
  have r' : rv (ctxOf u) .r14 = rv (ctxOf s) .r14 + rv (ctxOf s) .rcx :=
    rv_add r14 rfl (by omega)
  have urip : u.RIP = 0x4013ce := eff.rip
  refine land (.reg .word) urip (by decide) ?_
  show rv (ctxOf u) .r14 ≤ 0x5510d0 ∧ rv (ctxOf u) .rax + 8 ≤ rv (ctxOf u) .r14 ∧
    (rv (ctxOf u) .r14 - rv (ctxOf u) .rax) % 8 = 0 ∧ 0x4510c0 ≤ rv (ctxOf u) .rax
  rw [r', rv_keep k .rax (by decide)]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem s_3ef : StepOk postTable 0x4013ef := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4013ef := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row4013ef inv active step at_
  have k : Kept .rax s u := kept_of_effect eff rfl
  have rax : (ctxOf u).get .rax = (ctxOf s).get .rax + (0x8 : BitVec 8).signExtend 64 :=
    eff.writes
  obtain ⟨rhi, ar, md, alo⟩ : RegFact .word (vals (ctxOf s)) :=
    sourceReg (tbl := postTable) .word (by decide) c
  simp only [vals] at rhi ar md alo
  have y : ((0x8 : BitVec 8).signExtend 64).toNat = 8 := by decide +kernel
  have a' : rv (ctxOf u) .rax = rv (ctxOf s) .rax + 8 := rv_add rax y (by omega)
  have urip : u.RIP = 0x4013f3 := eff.rip
  refine land (.reg .wordAdded) urip (by decide) ?_
  show rv (ctxOf u) .r14 ≤ 0x5510d0 ∧ rv (ctxOf u) .rax ≤ rv (ctxOf u) .r14 ∧
    (rv (ctxOf u) .r14 - rv (ctxOf u) .rax) % 8 = 0 ∧ 0x4510c0 ≤ rv (ctxOf u) .rax
  rw [a', rv_keep k .r14 (by decide)]
  exact ⟨rhi, by omega, by omega, by omega⟩

theorem s_3f3 : StepOk postTable 0x4013f3 := by
  intro h s w i u es inv active step pc c
  have at_ : s.RIP = 0x4013f3 := BitVec.eq_of_toNat_eq pc
  have eff := effectAt F4011a0P00.row4013f3 inv active step at_
  have k : Kept .rbx s u := kept_of_effect eff rfl
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      ((ctxOf s).get .rax - (ctxOf s).get .r14 == 0) := eff.flags.2.2.2.1
  obtain ⟨rhi, ar, md, alo⟩ : RegFact .wordAdded (vals (ctxOf s)) :=
    sourceReg (tbl := postTable) .wordAdded (by decide) c
  simp only [vals] at rhi ar md alo
  have urip : u.RIP = 0x4013f6 := eff.rip
  refine land (.jcc 5 (some .word) none) urip (by decide) ⟨fun tk => ?_, fun _ => trivial⟩
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := (taken5 _).mp tk
  rw [zf, beq_eq_false_iff_ne, ne_eq, sub_eq_zero_iff] at z
  have ne : rv (ctxOf s) .rax ≠ rv (ctxOf s) .r14 := fun eq => z (BitVec.eq_of_toNat_eq eq)
  show rv (ctxOf u) .r14 ≤ 0x5510d0 ∧ rv (ctxOf u) .rax + 8 ≤ rv (ctxOf u) .r14 ∧
    (rv (ctxOf u) .r14 - rv (ctxOf u) .rax) % 8 = 0 ∧ 0x4510c0 ≤ rv (ctxOf u) .rax
  rw [rv_keep k .rax (by decide), rv_keep k .r14 (by decide)]
  exact ⟨rhi, by omega, md, alo⟩

set_option maxHeartbeats 4000000 in
theorem postStepsExcept : ∀ a ∈ postSrc, if a = 0x40139d then True else StepOk postTable a := by
  simp +decide only [postSrc, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, ↓reduceIte, true_and]
  exact ⟨s_3a0,
    jccStep postTable (.jcc32 4 0x1d69) 0x4013a2 4 none (some .entry),
    s_3a8, s_3ab, s_3ae,
    jccStep postTable (.jcc8 4 0x17) 0x4013b2 4 (some .words) (some .tail0),
    s_3b4,
    keepStep postTable F4011a0P00.row4013b7 0x4013b7 0x4013c0 .tail,
    keepStep postTable F4011a0P00.row4013c0 0x4013c0 0x4013c3 .tail,
    s_3c3, s_3c6,
    jccStep postTable (.jcc8 5 0xf5) 0x4013c9 5 (some .tail) (some .words),
    s_3cb,
    keepStep postTable F4011a0P00.row4013ce 0x4013ce 0x4013d0 .word,
    keepStep postTable F4011a0P00.row4013d0 0x4013d0 0x4013d3 .word,
    keepStep postTable F4011a0P00.row4013d3 0x4013d3 0x4013d7 .word,
    keepStep postTable F4011a0P00.row4013d7 0x4013d7 0x4013db .word,
    keepStep postTable F4011a0P00.row4013db 0x4013db 0x4013df .word,
    keepStep postTable F4011a0P00.row4013df 0x4013df 0x4013e3 .word,
    keepStep postTable F4011a0P00.row4013e3 0x4013e3 0x4013e7 .word,
    keepStep postTable F4011a0P00.row4013e7 0x4013e7 0x4013eb .word,
    keepStep postTable F4011a0P00.row4013eb 0x4013eb 0x4013ef .word,
    s_3ef, s_3f3,
    jccStep postTable (.jcc8 5 0xd8) 0x4013f6 5 (some .word) none⟩

theorem postStepsAt {a : Nat} (mem : a ∈ postSrc) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat = a)
    (c : Clause postTable a (ctxOf s)) (cont : a = 0x40139d → s.regValue .r14 = 0x4510c0 ∧ 16 ≤ (s.regValue .r15).toNat ∧ (s.regValue .r15).toNat ≤ 0x100010) :
    Clause postTable u.RIP.toNat (ctxOf u) := by
  by_cases eq : a = 0x40139d
  · rw [eq] at c
    exact s_39d_at inv active step (pc.trans eq) c (cont eq)
  · have ordinary := postStepsExcept a mem
    rw [ite_eq_right eq] at ordinary
    exact ordinary inv active step pc c

theorem postSteps (cont : AtCont) : ∀ a ∈ postSrc, StepOk postTable a := by
  intro a mem h s w i u es inv active step pc c
  apply postStepsAt mem inv active step pc c
  rintro rfl
  exact cont inv active (BitVec.eq_of_toNat_eq pc)

/-! ### Where a selected PID-1 step lands -/

/-- `into_gen` for targets that are not the return PC of any crypto call (they may lie inside
`gate_phase`). -/
theorem into_crypto (p : Premises) (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (calls : All.allEntries.all (callOk tgts) = true)
    (bounds : ∀ n ∈ tgts, ReleasePC.reached n = true ∧
      ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n)
    {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨
      ∃ f tail, callStack h = f :: tail ∧ readCall f ∧ u.RIP = f.continuation :=
  lands_from_or_read_return srcs tgts sweep calls (fun n mem => (bounds n mem).1) inv active step
    (p.switch inv active) (ret_top p inv active) selU target

/-! ### The walk invariant -/

theorem clause_completed {tbl : Table}
    (none : ((Coverage.syscallRows.map Prod.fst).all fun n =>
      decide (n + 2 < 2 ^ 64) && (tbl.lookup (n + 2)).isNone) = true)
    {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry) (v : BitVec 64) :
    Clause tbl (entry.complete v).RIP.toNat (entry.complete v) := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst :=
    List.mem_map.mpr ⟨_, regs.row, rfl⟩
  have ok := List.all_eq_true.mp none _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
  unfold Clause
  rw [syscallComplete_rip, rip, toNat_add_two, Nat.mod_eq_of_lt ok.1, ok.2]
  trivial

theorem Inv.boot {tbl : Table} (entry : tbl.lookup 0x400000 = none) {b s}
    (loaded : sBoot installed gateElf b = some s) : Inv tbl s := by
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
  rw [at_, entry]
  trivial

/-- A walk's invariant at every reached state. -/
theorem inv_of (p : Premises) (tbl : Table) (srcs : List Nat)
    (steps : ∀ a ∈ srcs, StepOk tbl a)
    (sweep : All.allEntries.all (intoOk srcs (tbl.map Prod.fst)) = true)
    (calls : All.allEntries.all (callOk (tbl.map Prod.fst)) = true)
    (bounds : ∀ n ∈ tbl.map Prod.fst, ReleasePC.reached n = true ∧
      ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n)
    (completed : ((Coverage.syscallRows.map Prod.fst).all fun n =>
      decide (n + 2 < 2 ^ 64) && (tbl.lookup (n + 2)).isNone) = true)
    (entry : tbl.lookup 0x400000 = none)
    (reads : tbl.lookup 0x400b7e = none ∧ tbl.lookup 0x400cf0 = none)
    {h s w} (inv : Invariant installed h s w) : Inv tbl s := by
  refine (History.historyOfInvariant (A := fun _ s => Inv tbl s)
    (fun _ loaded => Inv.boot entry loaded) ?_ inv).1
  intro h e held _ w source step
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    intro ctx vis
    rcases pid1_run_row_or_syscall source active step with row | ⟨task, entry, found, phase, _⟩
    · have selU := selected_of_row row active
      cases visible_selected selU vis
      cases look : tbl.lookup u.RIP.toNat with
      | none =>
        show Clause tbl u.RIP.toNat (ctxOf u)
        unfold Clause
        rw [look]
        trivial
      | some sh =>
        have target : u.RIP.toNat ∈ tbl.map Prod.fst :=
          List.mem_map.mpr ⟨_, mem_of_lookup look, rfl⟩
        rcases into_crypto p srcs (tbl.map Prod.fst) sweep calls bounds source active step selU
            target with src | ⟨f, tail, head, call, landed⟩
        · have c : Clause tbl s.RIP.toNat (ctxOf s) :=
            held (ctxOf s) (Control.activeContext active.1 active.2)
          exact steps _ src source active step rfl c
        · exfalso
          rcases readCall_continuation (h := h) (by rw [head]; exact List.mem_cons_self) call with
            ⟨_, cont⟩ | ⟨_, cont⟩
          · rw [landed, cont] at look
            rw [show (0x400b7e : BitVec 64).toNat = 0x400b7e from rfl, reads.1] at look
            cases look
          · rw [landed, cont] at look
            rw [show (0x400cf0 : BitVec 64).toNat = 0x400cf0 from rfl, reads.2] at look
            cases look
    · rw [hidden_of_carries found (Or.inl phase)] at vis
      cases vis
  · have mi := p.machine source
    obtain ⟨frame, _⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers source mi step
      (fun i eq sel => own ⟨i, eq, sel⟩)
    intro ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact held ctx old
    · exact clause_completed completed (Sub.Pid1Stack.measured_of_carries mi found carries) v

/-! ### The checks of the tables -/

set_option maxRecDepth 32768 in
private theorem preSweep : All.allEntries.all (intoOk preSrc (preTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem preCalls : All.allEntries.all (callOk (preTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem postSweep :
    All.allEntries.all (intoOk postSrc (postTable.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem postCalls : All.allEntries.all (callOk (postTable.map Prod.fst)) = true := by
  decide +kernel

/-- The table's PCs are reached gate PCs and no crypto call returns to one; no syscall
completes at one; the entry point and the read continuations are not among them. -/
def tableOk (tbl : Table) : Bool :=
  ((tbl.map Prod.fst).all fun n =>
    ReleasePC.reached n && ReleasePC.cryptoCalls.all fun row => row.2.2 != n) &&
  ((Coverage.syscallRows.map Prod.fst).all fun n =>
    decide (n + 2 < 2 ^ 64) && (tbl.lookup (n + 2)).isNone) &&
  (tbl.lookup 0x400000).isNone && (tbl.lookup 0x400b7e).isNone && (tbl.lookup 0x400cf0).isNone

set_option maxRecDepth 32768 in
private theorem preOk : tableOk preTable = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem postOk : tableOk postTable = true := by decide +kernel

theorem inv_of_ok (p : Premises) (tbl : Table) (srcs : List Nat)
    (steps : ∀ a ∈ srcs, StepOk tbl a)
    (sweep : All.allEntries.all (intoOk srcs (tbl.map Prod.fst)) = true)
    (calls : All.allEntries.all (callOk (tbl.map Prod.fst)) = true) (ok : tableOk tbl = true)
    {h s w} (inv : Invariant installed h s w) : Inv tbl s := by
  simp only [tableOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨pcs, completed⟩, entry⟩, read1⟩, read2⟩ := ok
  refine inv_of p tbl srcs steps sweep calls (fun n mem => ?_) completed entry ⟨read1, read2⟩ inv
  have one := List.all_eq_true.mp pcs n mem
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at one
  exact ⟨one.1, fun row rmem => one.2 row rmem⟩

/-! ### Results -/

/-- The first walk's fact at the AES-GCM open call. -/
theorem atCall_of (p : Premises) (rbx : RbxExit) : AtCall := by
  intro h s w inv active pc
  have walk := inv_of_ok p preTable preSrc (preSteps rbx) preSweep preCalls preOk inv
  have c := walk (ctxOf s) (Control.activeContext active.1 active.2)
  have at_ : (ctxOf s).RIP.toNat = 0x401398 := by
    show s.RIP.toNat = _
    rw [pc]
    rfl
  rw [at_] at c
  obtain ⟨flo, fhi, rb⟩ : RegFact .fifteen (vals (ctxOf s)) := sourceReg .fifteen (by decide) c
  simp only [vals] at flo fhi rb
  exact ⟨BitVec.eq_of_toNat_eq rb, flo, Nat.le_of_lt_succ fhi⟩

/-- A store of the wipe through `rax`. -/
theorem storeOk (p : Premises) (cont : AtCont) {a k : BitVec 64}
    (spec : WriteSpec a (.regDisp 0 k 1)) (sh : RegShape) (kn : Nat)
    (far : ∀ v, RegFact sh v → v.a + kn < 0x5510dc)
    (look : postTable.lookup a.toNat = some (.reg sh) := by decide)
    (kv : k.toNat = kn := by rfl) : Tail.StoreOk a.toNat := by
  intro h s w i u es inv active pc step x lo hi
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have walk := inv_of_ok p postTable postSrc (postSteps cont) postSweep postCalls postOk inv
  have c : Clause postTable a.toNat (ctxOf s) := by
    rw [← pc]
    exact walk (ctxOf s) (Control.activeContext active.1 active.2)
  have fact : RegFact sh (vals (ctxOf s)) := source look c
  have below := far _ fact
  refine (spec inv active at_ step).1 x ?_
  rintro ⟨j, jlt, eq⟩
  obtain rfl : j = 0 := by omega
  have g : (gpr64 s 0).toNat = rv (ctxOf s) .rax := rfl
  have z : (BitVec.ofNat 64 0 : BitVec 64).toNat = 0 := rfl
  have addr : (gpr64 s 0 + k + BitVec.ofNat 64 0).toNat = rv (ctxOf s) .rax + kn := by
    simp only [vals] at below
    rw [BitVec.toNat_add, BitVec.toNat_add, kv, g, z, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [addr] at eq
  simp only [vals] at below
  omega

theorem tailFar : ∀ v, RegFact .tail v → v.a + 0 < 0x5510dc := by
  intro v fact
  obtain ⟨_, _, _, d1, sum, _⟩ := fact
  omega

theorem wordFar (kn : Nat) (le : kn ≤ 7) : ∀ v, RegFact .word v → v.a + kn < 0x5510dc := by
  intro v fact
  obtain ⟨rhi, ar, _, _⟩ := fact
  omega

/-- The `gate_phase` stores of the WEIGHTS tail keep the model descriptor. -/
theorem phaseStoresKeep_of (p : Premises) (store : Tail.StoreOk 0x403216) (rbx : RbxExit)
    (cont : AtCall → AtCont) : Tail.PhaseStoresKeep := by
  have c : AtCont := cont (atCall_of p rbx)
  intro h s w i u es inv active _ mem step
  simp only [Tail.phaseStores, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with e | e | e | e | e | e | e | e | e | e <;>
    first
    | exact store inv active e step
    | exact (storeOk p c W4011a0P00.write4013c0 .tail 0 tailFar) inv active e step
    | exact (storeOk p c W4011a0P00.write4013d0 .word 0 (wordFar 0 (by decide))) inv active e step
    | exact (storeOk p c W4011a0P00.write4013d3 .word 1 (wordFar 1 (by decide))) inv active e step
    | exact (storeOk p c W4011a0P00.write4013d7 .word 2 (wordFar 2 (by decide))) inv active e step
    | exact (storeOk p c W4011a0P00.write4013db .word 3 (wordFar 3 (by decide))) inv active e step
    | exact (storeOk p c W4011a0P00.write4013df .word 4 (wordFar 4 (by decide))) inv active e step
    | exact (storeOk p c W4011a0P00.write4013e3 .word 5 (wordFar 5 (by decide))) inv active e step
    | exact (storeOk p c W4011a0P00.write4013e7 .word 6 (wordFar 6 (by decide))) inv active e step
    | exact (storeOk p c W4011a0P00.write4013eb .word 7 (wordFar 7 (by decide))) inv active e step

end ProvableZdr.Gate.Proof.Pid1Entries.Wipe
