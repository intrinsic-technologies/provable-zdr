import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Census.StackAligned
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.TailKeeps

/-! # Register walks over a table, with callee returns and earlier edges

The walks of `PhaseLoops*` are the register walks of `PhaseWipe.lean` (`Wipe.inv_of`)
with three changes:
* a fact is a predicate `G sh v` on the register values `v r = (ctx.get r).toNat`, so one set of
  step lemmas serves every table;
* a step sees the walk's invariant at the source of every earlier edge (`StepOk`). The history
  induction (`History.historyOfInvariant`) supplies it. A step after a CALL reads its facts off
  the walk at the CALL's anchor, through a kept-since row;
* a CALL may return into the table (`callBack`): then every RET of its callee is a source, and
  `landsFrom` finds that source through `FnTop` (the RET lies in the function the top frame's CALL
  entered).

`StoreWithin pc lo hi`: the store at `pc` writes only inside `[lo, hi)`. Both `SlotLoose.StoreKeeps`
and the fd-slot form follow from it.

This file sits below `Machine/Invariant.lean`. Besides the step lemmas it has the source-facts
engine (`StepOkS`, `landsFromS`, `inv_ofS`): the switch bound, the RET alignment and the live
frames come from `SourceFacts` instead of the global `Premises`, so a walk run with it can supply
a fact that the history induction consumes. `PhaseLoopsWalk.lean` keeps the `Premises` forms
(`keeps_of_within`, `landsFrom`, `inv_of`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus Census.Prov
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Pid1Entries (Taken intoOk selected_of_row visible_selected hidden_of_carries)
open Pid1Entries.Tail (Ctx ctxOf rv rv_keep mem_of_lookup toNat_add_two)

/-! ### Stores inside an interval -/

/-- PID 1's selected step at `pc` writes only inside `[lo, hi)`. -/
def StoreWithin (pc lo hi : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ a, (a < lo ∨ hi ≤ a) → Control.gateByte u a = Control.gateByte s a

/-- The interval proof may use the facts available at the issuing state. -/
def StoreWithinOf (F : List Edge → KernelState → Prop) (pc lo hi : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → F h s → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ a, (a < lo ∨ hi ≤ a) → Control.gateByte u a = Control.gateByte s a

/-- A `.regDisp r k width` store whose base register lies in `[lo, hi - k - width]`. -/
theorem within_regDisp_of {F : List Edge → KernelState → Prop} {pc : BitVec 64} {r : Fin 16} {k : BitVec 64} {width lo hi : Nat}
    (spec : WriteSpec pc (.regDisp r k width))
    (bound : ∀ {h s w}, Invariant installed h s w → F h s → Control.selected s → s.RIP = pc →
      lo ≤ (gpr64 s r).toNat + k.toNat ∧ (gpr64 s r).toNat + k.toNat + width ≤ hi)
    (small : hi ≤ 2 ^ 64) : StoreWithinOf F pc.toNat lo hi := by
  intro h s w i u es inv facts active at_ step a out
  have pcEq : s.RIP = pc := BitVec.eq_of_toNat_eq at_
  obtain ⟨blo, bhi⟩ := bound inv facts active pcEq
  refine (spec inv active pcEq step).1 a ?_
  rintro ⟨j, jlt, eq⟩
  have addr : (gpr64 s r + k + BitVec.ofNat 64 j).toNat = (gpr64 s r).toNat + k.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [addr] at eq
  omega

/-- A `.regDisp r k width` store whose base register lies in `[lo, hi - k - width]`. -/
theorem within_regDisp {pc : BitVec 64} {r : Fin 16} {k : BitVec 64} {width lo hi : Nat}
    (spec : WriteSpec pc (.regDisp r k width))
    (bound : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = pc →
      lo ≤ (gpr64 s r).toNat + k.toNat ∧ (gpr64 s r).toNat + k.toNat + width ≤ hi)
    (small : hi ≤ 2 ^ 64) : StoreWithin pc.toNat lo hi :=
  fun inv => within_regDisp_of (F := fun _ _ => True) spec (fun inv _ => bound inv) small inv trivial

/-! ### Facts on register values -/

/-- The register values of a context. -/
abbrev Vals := X86.Syntax.Reg → Nat

abbrev vals (ctx : Ctx) : Vals := fun r => rv ctx r

inductive Shape (R : Type) where
  | reg (sh : R)
  | jcc (cc : BitVec 4) (taken fall : Option R)
  deriving DecidableEq

section Walk
variable {R : Type} (G : R → Vals → Prop)

def OptFact : Option R → Ctx → Prop
  | none, _ => True
  | some sh, ctx => G sh (vals ctx)

def Fact : Shape R → Ctx → Prop
  | .reg sh, ctx => G sh (vals ctx)
  | .jcc cc t f, ctx => (Taken cc ctx → OptFact G t ctx) ∧ (¬ Taken cc ctx → OptFact G f ctx)

abbrev Table (R : Type) := List (Nat × Shape R)

def Clause (tbl : Table R) (pc : Nat) (ctx : Ctx) : Prop :=
  match tbl.lookup pc with
  | none => True
  | some sh => Fact G sh ctx

def Inv (tbl : Table R) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → Clause G tbl ctx.RIP.toNat ctx

/-- One selected step from `a`, given the walk at the source of every earlier edge. -/
def StepOk (tbl : Table R) (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w →
    (∀ {pre x tail}, h = pre ++ x :: tail → Inv G tbl x.before) → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
    Clause G tbl a (ctxOf s) → Clause G tbl u.RIP.toNat (ctxOf u)


/-- `StepOk` with the source facts of the step's source state. -/
def StepOkS (tbl : Table R) (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Inv G tbl x.before) → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
    Clause G tbl a (ctxOf s) → Clause G tbl u.RIP.toNat (ctxOf u)

variable {G}

theorem source {tbl : Table R} {ctx : Ctx} {a : Nat} {sh : Shape R} (look : tbl.lookup a = some sh)
    (c : Clause G tbl a ctx) : Fact G sh ctx := by
  unfold Clause at c
  rw [look] at c
  exact c

theorem sourceReg {tbl : Table R} {ctx : Ctx} {a : Nat} {sh : R}
    (look : tbl.lookup a = some (.reg sh)) (c : Clause G tbl a ctx) : G sh (vals ctx) :=
  source look c

theorem land {tbl : Table R} {u : KernelState} {next : BitVec 64} (sh : Shape R)
    (rip : u.RIP = next) (look : tbl.lookup next.toNat = some sh) (fact : Fact G sh (ctxOf u)) :
    Clause G tbl u.RIP.toNat (ctxOf u) := by
  unfold Clause
  rw [rip, look]
  exact fact

theorem landNone {tbl : Table R} {u : KernelState} (look : tbl.lookup u.RIP.toNat = none) :
    Clause G tbl u.RIP.toNat (ctxOf u) := by
  unfold Clause
  rw [look]
  trivial

theorem clause_at {tbl : Table R} {s : KernelState} (inv : Inv G tbl s)
    (active : Control.selected s) : Clause G tbl s.RIP.toNat (ctxOf s) :=
  inv (ctxOf s) (Control.activeContext active.1 active.2)

/-- An instruction that writes at most `d`, with the value of `d` after it given by `val`. -/
theorem regStep (tbl : Table R) (a : Nat) (next : BitVec 64) (sh sh' : R)
    (d : X86.Syntax.Reg) (F : Vals → Nat)
    (eff : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP.toNat = a →
      u.RIP = next ∧ Kept d s u ∧ (G sh (vals (ctxOf s)) → rv (ctxOf u) d = F (vals (ctxOf s))))
    (move : ∀ v v' : Vals, (∀ r, r ≠ d → v' r = v r) → v' d = F v → G sh v → G sh' v')
    (look : tbl.lookup a = some (.reg sh) := by decide)
    (lookN : tbl.lookup next.toNat = some (.reg sh') := by decide) : StepOk G tbl a := by
  intro h s w i u es inv _ active step pc c
  obtain ⟨rip, k, val⟩ := eff inv active step pc
  have fact := sourceReg look c
  exact land (.reg sh') rip lookN
    (move _ _ (fun r ne => rv_keep k r ne) (val fact) fact)

/-- An instruction that writes at most `d`, which the fact does not read. -/
theorem keepStep (tbl : Table R) (a : Nat) (next : BitVec 64) (sh : R) (d : X86.Syntax.Reg)
    (eff : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP.toNat = a → u.RIP = next ∧ Kept d s u)
    (move : ∀ v v' : Vals, (∀ r, r ≠ d → v' r = v r) → G sh v → G sh v')
    (look : tbl.lookup a = some (.reg sh) := by decide)
    (lookN : tbl.lookup next.toNat = some (.reg sh) := by decide) : StepOk G tbl a := by
  intro h s w i u es inv _ active step pc c
  obtain ⟨rip, k⟩ := eff inv active step pc
  exact land (.reg sh) rip lookN (move _ _ (fun r ne => rv_keep k r ne) (sourceReg look c))

theorem vals_eq {s u : KernelState} (gpr : u.GPR = s.GPR) : vals (ctxOf u) = vals (ctxOf s) := by
  funext r
  show (u.regValue r).toNat = (s.regValue r).toNat
  unfold X86.State.regValue
  simp only [gpr]

theorem jccStep (tbl : Table R) (f : JumpForm) (a : BitVec 64) (cc : BitVec 4)
    (t fl : Option R)
    (look : tbl.lookup a.toNat = some (.jcc cc t fl) := by decide)
    (form : (∃ d, f = .jcc8 cc d) ∨ (∃ d, f = .jcc32 cc d) := by
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩)
    (checked : f.check a = true := by decide +kernel)
    (lookT : tbl.lookup (f.target a).toNat = t.map Shape.reg := by decide)
    (lookF : tbl.lookup (BitVec.add a (BitVec.ofNat 64 f.length)).toNat =
      fl.map Shape.reg := by decide)
    (range : 0x400000 ≤ a.toNat ∧ a.toNat < 0x407000 := by decide) : StepOk G tbl a.toNat := by
  intro h s w i u es inv _ active step pc c
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have lo : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 := by rw [at_]; exact range
  obtain ⟨_, _, gpr, target⟩ := Receive.jumpForm_step_exact f inv.endpoint.refined.machine active
    lo.1 lo.2 (by rw [at_]; exact checked) step
  have ev := vals_eq gpr
  have rip : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then f.target s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 f.length) := by
    rcases form with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> exact target
  have move : ∀ (o : Option R) (x : BitVec 64), u.RIP = x →
      tbl.lookup x.toNat = o.map Shape.reg → OptFact G o (ctxOf s) →
      Clause G tbl u.RIP.toNat (ctxOf u) := by
    intro o x ux lk fact
    unfold Clause
    rw [ux, lk]
    cases o with
    | none => trivial
    | some sh =>
      show G sh (vals (ctxOf u))
      rw [ev]
      exact fact
  have fact : Fact G (.jcc cc t fl) (ctxOf s) := source look c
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

theorem jmpStep (tbl : Table R) (f : JumpForm) (a : BitVec 64) (sh : R)
    (look : tbl.lookup a.toNat = some (.reg sh) := by decide)
    (form : (∃ d, f = .jmp8 d) ∨ (∃ d, f = .jmp32 d) := by
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩)
    (checked : f.check a = true := by decide +kernel)
    (lookT : tbl.lookup (f.target a).toNat = some (.reg sh) := by decide)
    (range : 0x400000 ≤ a.toNat ∧ a.toNat < 0x407000 := by decide) : StepOk G tbl a.toNat := by
  intro h s w i u es inv _ active step pc c
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have lo : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 := by rw [at_]; exact range
  obtain ⟨_, _, gpr, target⟩ := Receive.jumpForm_step_exact f inv.endpoint.refined.machine active
    lo.1 lo.2 (by rw [at_]; exact checked) step
  have rip : u.RIP = f.target a := by
    rw [← at_]
    rcases form with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> exact target
  refine land (.reg sh) rip lookT ?_
  show G sh (vals (ctxOf u))
  rw [vals_eq gpr]
  exact sourceReg look c

theorem StepOk.src {tbl : Table R} {a : Nat} (st : StepOk G tbl a) : StepOkS G tbl a :=
  fun inv _ => st inv

end Walk

/-! ### Effects of census rows -/

theorem gEff (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat = row.pc.toNat) : (row.effect (attemptState s i.bits)).Holds s u :=
  (WriteCensus.gateStepExactBacking row inv.endpoint.refined.machine active
    (BitVec.eq_of_toNat_eq pc) step).1

theorem fEff (row : FastEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat = row.pc.toNat) : (row.effect (attemptState s i.bits)).Holds s u :=
  (WriteCensus.fastStepExactBacking row inv.endpoint.refined.machine active
    (BitVec.eq_of_toNat_eq pc) step).1

/-! ### Where a selected PID-1 step lands -/

/-- A CALL that returns into the table returns from a source: every RET of its callee is one. -/
def callBack (srcs tgts : List Nat) (row : Nat × Flow) : Bool :=
  match row.2 with
  | .call t c => !tgts.contains c || (retsOf t).all srcs.contains
  | _ => true

/-- Every census RET row pops. -/
def retPops (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .ord .retPop .ret => true
  | .ord _ .ret => false
  | _ => true

set_option maxRecDepth 32768 in
theorem allEntries_retPops : All.allEntries.all retPops = true := by decide +kernel

/-- `ret_top` from the source facts: the RET alignment of the carried stack-switch fact and the
carried live frames. -/
theorem ret_topS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s) (ret : Pid1Phase.RetSuccessor s) :
    ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation := by
  obtain ⟨lo, hi, opcode⟩ := ret
  obtain ⟨f, tail, head, slot⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
    ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) sf.extra.stack.toSS inv active lo hi opcode
  have saved := sf.extra.liveFrames f (by rw [head]; exact List.mem_cons_self)
  exact ⟨f, tail, head, saved.stackTop_eq active slot⟩

/-- `landsFrom` from the source facts. -/
theorem landsFromS (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (calls : successors.all (callBack srcs tgts) = true)
    (bounds : ∀ n ∈ tgts, ReleasePC.reached n = true ∧
      ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n)
    {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) : s.RIP.toNat ∈ srcs := by
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have reached := gate_reached_of_gateInstruction gate
    obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached reached
    have hok := List.all_eq_true.mp sweep (s.RIP, kind) hmem
    refine Classical.byContradiction fun src => ?_
    have srcb : srcs.contains s.RIP.toNat = false := by
      cases c : srcs.contains s.RIP.toNat with
      | false => rfl
      | true => exact (src (List.contains_iff_mem.mp c)).elim
    have hspec := hspecFn inv active rfl step
    dsimp only [intoOk] at hok
    rw [srcb] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    have miss {n : Nat} (ok : (!tgts.contains n) = true) (at_ : u.RIP.toNat = n) : False := by
      rw [← at_, List.contains_iff_mem.mpr target] at ok
      cases ok
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := hspec
      exact Sub.Pid1Stack.noCarries_of_selected selU found (Or.inl phase)
    | ord se np =>
      obtain ⟨row, hse, hnp⟩ := hspec
      cases np with
      | fall nxt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | branch tgt fallOpt =>
        cases fallOpt with
        | none =>
          rcases hnp.2.2.2.2 with ht | ⟨_, hbad, _, _⟩
          · exact miss hok (congrArg BitVec.toNat ht)
          · cases hbad
        | some fl =>
          simp only [Bool.and_eq_true] at hok
          rcases hnp.2.2.2.2 with ht | ⟨f, hf, hrip, _⟩
          · exact miss hok.1 (congrArg BitVec.toNat ht)
          · cases Option.some.inj hf
            exact miss hok.2 (congrArg BitVec.toNat hrip)
      | callDirect tgt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | callIndirect tgt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | rep fl =>
        simp only [Bool.and_eq_true] at hok
        rcases hnp.2.2.2 with hsame | hf
        · exact miss hok.1 (congrArg BitVec.toNat hsame)
        · exact miss hok.2 (congrArg BitVec.toNat hf)
      | switch j =>
        obtain ⟨hrip, hbound⟩ := hnp
        have hlt := sf.extra.stack.toSS.switch.bound active j hrip
        have one := List.all_eq_true.mp hok (j.index s).toNat (List.mem_range.mpr hlt)
        exact miss one (congrArg BitVec.toNat (hbound hlt).1)
      | ret =>
        obtain ⟨f, tail, head, top⟩ := ret_topS inv sf active hnp.1
        have live : f ∈ callStack h := head ▸ List.mem_cons_self
        obtain ⟨_, _, _, cont⟩ := frame_fn inv live
        have landed : u.RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by
          rw [hnp.2, top]; exact cont
        have pops := List.all_eq_true.mp allEntries_retPops _ hmem
        have retMem : (s.RIP.toNat, Flow.ret) ∈ successors := by
          have m := row_mem hmem
          cases se <;> simp_all [retPops, flowOf]
        have inRets := mem_retsOf retMem
        have callMem := selected_top_frame_flow inv (parts_of_src sf) (past_of_src sf) active
          reached head
        have ok := List.all_eq_true.mp calls _ callMem
        simp only [callBack] at ok
        rw [← landed, List.contains_iff_mem.mpr target, Bool.not_true, Bool.false_or,
          List.all_eq_true] at ok
        exact src (List.contains_iff_mem.mp (ok _ inRets))
  · obtain ⟨_, _, _, hstk⟩ := LiveCryptoDF.liveCrypto_step_stack inv live active step
    obtain ⟨reached, notRet⟩ := bounds _ target
    rcases hstk with ⟨unreached, _, _⟩ |
        ⟨_, _, _, _, ret, _, call, _, _, _, rip, _, _, lo, hi, _⟩
    · rw [reached] at unreached
      cases unreached
    · have eq : u.RIP.toNat = ret := by
        rw [rip]
        show ret % 2 ^ 64 = ret
        exact Nat.mod_eq_of_lt (by omega)
      exact (notRet _ call.call eq.symm).elim

/-! ### The walk invariant -/

section Inv
variable {R : Type} {G : R → Vals → Prop}

/-- The table's PCs are reached gate PCs and no crypto call returns to one; no syscall
completes at one; the entry point is not among them. -/
def tableOk (tbl : Table R) : Bool :=
  ((tbl.map Prod.fst).all fun n =>
    ReleasePC.reached n && ReleasePC.cryptoCalls.all fun row => row.2.2 != n) &&
  ((Coverage.syscallRows.map Prod.fst).all fun n =>
    decide (n + 2 < 2 ^ 64) && (tbl.lookup (n + 2)).isNone) &&
  (tbl.lookup 0x400000).isNone

theorem clause_completed {tbl : Table R}
    (none : ((Coverage.syscallRows.map Prod.fst).all fun n =>
      decide (n + 2 < 2 ^ 64) && (tbl.lookup (n + 2)).isNone) = true)
    {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry) (v : BitVec 64) :
    Clause G tbl (entry.complete v).RIP.toNat (entry.complete v) := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst :=
    List.mem_map.mpr ⟨_, regs.row, rfl⟩
  have ok := List.all_eq_true.mp none _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
  unfold Clause
  rw [syscallComplete_rip, rip, toNat_add_two, Nat.mod_eq_of_lt ok.1, ok.2]
  trivial

theorem Inv.boot {tbl : Table R} (entry : tbl.lookup 0x400000 = none) {b s}
    (loaded : sBoot installed gateElf b = some s) : Inv G tbl s := by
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
theorem inv_ofS (tbl : Table R) (srcs : List Nat)
    (steps : ∀ a ∈ srcs, StepOkS G tbl a)
    (sweep : All.allEntries.all (intoOk srcs (tbl.map Prod.fst)) = true)
    (calls : successors.all (callBack srcs (tbl.map Prod.fst)) = true)
    (ok : tableOk tbl = true) {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) :
    Inv G tbl s := by
  simp only [tableOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨pcs, completed⟩, entry⟩ := ok
  have bounds : ∀ n ∈ tbl.map Prod.fst, ReleasePC.reached n = true ∧
      ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n := by
    intro n mem
    have one := List.all_eq_true.mp pcs n mem
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at one
    exact ⟨one.1, fun row rmem => one.2 row rmem⟩
  refine (History.historyOfInvariant (A := fun h s => SourceFacts h s → Inv G tbl s)
    (fun _ loaded _ => Inv.boot entry loaded) ?_ inv).1 sf
  intro h e held earlier w source step sfU
  have sfS : SourceFacts h e.before := src_prefix sfU (tail := []) rfl
  have heldS : Inv G tbl e.before := held sfS
  have before : ∀ {pre x tail}, h = pre ++ x :: tail → Inv G tbl x.before :=
    fun split => (earlier split).1 (src_prefix sfS split)
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    intro ctx vis
    rcases pid1_run_row_or_syscall source active step with row | ⟨task, entry, found, phase, _⟩
    · have selU := selected_of_row row active
      cases visible_selected selU vis
      cases look : tbl.lookup u.RIP.toNat with
      | none => exact landNone look
      | some sh =>
        have target : u.RIP.toNat ∈ tbl.map Prod.fst :=
          List.mem_map.mpr ⟨_, mem_of_lookup look, rfl⟩
        have from_ := landsFromS srcs (tbl.map Prod.fst) sweep calls bounds source sfS active step
          selU target
        exact steps _ from_ source sfS before active step rfl (clause_at heldS active)
    · rw [hidden_of_carries found (Or.inl phase)] at vis
      cases vis
  · have mi := sfS.machine
    obtain ⟨frame, _⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers source mi step
      (fun i eq sel => own ⟨i, eq, sel⟩)
    intro ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact heldS ctx old
    · exact clause_completed completed (Sub.Pid1Stack.measured_of_carries mi found carries) v


end Inv

end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
