import ProvableZdr.Gate.Proof.Sub.Kept.Static

/-! # The function of PID 1's top frame

`fnTop_of_parts`: `FnTop` holds at every source of the history, by induction on its length.
`fn_of_top` is the form the engine reads at a RET.

The step follows the case split of `Sub.Pid1Stack.pid1Chain_step`.
* A selected gate instruction, by its census row (`fnTop_gate`). A row that neither calls nor
  returns keeps the stack and stays in its function, except the jump `0x40000f → 0x400083`
  from the entry stub, which runs with no live frame because no CALL targets `0x400000`. The
  retire at `0x400083` empties the stack and lands in `gate_stop`, a root function. A CALL
  pushes a frame whose static target is the measured callee, a function entry. A RET pops the
  top frame `f` to its continuation, which lies in the function of `f`'s CALL: the only CALLs
  whose continuation starts another function are the two panic CALLs, whose callees
  (`panicTargets`) have no RET, while the function of the RET is the target of `f`'s CALL.
* A step inside a live crypto call (`fnTop_crypto`): outside the measured text, or the return
  to the continuation of the crypto CALL, which lies in the function of the CALL.
* Any other edge (`fnTop_nonOwn`) keeps the stack. PID 1's contexts after it were contexts
  before it, or complete a carried call, whose return point lies in the function of its
  SYSCALL.

The static facts are `decide +kernel` checks over the census rows (`allEntries_fn`), the crypto
calls (`crypto_fn`) and the syscall sites (`syscall_fn`). `flowAt` of a row is the row's flow
because the PCs of `successors` are distinct (`successors_fresh`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.Kept

/-! ## Static checks over the census rows -/

/-- The callees of the two panic CALLs `0x405e1a` and `0x405e44`, whose continuations start
other functions. They never return: neither function has a RET. -/
def panicTargets : List Nat := [0x405e40, 0x405e30]

/-- A successor stays in the function of its source, except the jump from the entry stub to
`gate_stop`. -/
def sameFn (pc t : Nat) : Bool := fnOf t == fnOf pc || (pc == 0x40000f && t == 0x400083)

/-- Every successor of a row that neither calls nor returns. -/
def nextFn (pc : Nat) : NextPC → Bool
  | .fall n => sameFn pc n.toNat
  | .branch t none => sameFn pc t.toNat
  | .branch t (some f) => sameFn pc t.toNat && sameFn pc f.toNat
  | .rep f => sameFn pc f.toNat
  | .switch j => (List.range j.count).all fun k => sameFn pc (rodataTarget (j.offset + 8 * k)).toNat
  | _ => false

/-- A CALL of length `n` at `pc` to `t`: not the entry stub, a measured target is a function
entry, and the continuation stays in the caller's function unless the callee is a panic
target. -/
def callFn (pc n t : Nat) : Bool :=
  t != 0x400000 && (!ReleasePC.reached t || fnOf t == t) &&
    (fnOf (pc + n) == fnOf pc || panicTargets.contains t)

def callRow (pc n : Nat) : NextPC → Bool
  | .callDirect t => callFn pc n t.toNat
  | .callIndirect t => callFn pc n t.toNat
  | _ => false

def retRow (pc : Nat) : NextPC → Bool
  | .ret => !panicTargets.contains (fnOf pc)
  | _ => false

/-- One census row. -/
def rowFn (pc : Nat) : StepKind → Bool
  | .sys => true
  | .ord se np =>
    match se with
    | .callPush n => callRow pc n np
    | .retPop => retRow pc np
    | .retireConst _ => pc == 0x400083 && nextFn pc np
    | _ => nextFn pc np

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem allEntries_fn : All.allEntries.all (fun p => rowFn p.1.toNat p.2) = true := by
  decide +kernel

theorem rowFn_of_mem {pc : BitVec 64} {k : StepKind} (mem : (pc, k) ∈ All.allEntries) :
    rowFn pc.toNat k = true :=
  List.all_eq_true.mp allEntries_fn _ mem

theorem crypto_fn : ∀ r ∈ ReleasePC.cryptoCalls, fnOf r.2.2 = fnOf r.1 := by decide +kernel

/-- A syscall site: reached, in the text, and its continuation stays in its function. -/
def sysOk (pc : Nat) : Bool :=
  ReleasePC.reached pc && decide (pc < 0x407000) && fnOf (pc + 2) == fnOf pc

theorem syscallRows_fn : Coverage.syscallRows.all (fun r => sysOk r.1) = true := by
  decide +kernel

theorem syscall_fn {pc : BitVec 64} {nr : Nat} (row : (pc.toNat, nr) ∈ Coverage.syscallRows) :
    ReleasePC.reached pc.toNat = true ∧ pc.toNat < 0x407000 ∧
      fnOf (pc.toNat + 2) = fnOf pc.toNat := by
  have ok := List.all_eq_true.mp syscallRows_fn _ row
  simp only [sysOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

/-! ## The flow of a census row -/

/-- The PCs of a list of rows are distinct and at least `0x400000`; `seen` marks those already
passed. -/
def keysFresh : List (Nat × Flow) → Nat → Bool
  | [], _ => true
  | p :: ps, seen => decide (0x400000 ≤ p.1) && !seen.testBit (p.1 - 0x400000) &&
      keysFresh ps (seen ||| 1 <<< (p.1 - 0x400000))

set_option maxRecDepth 65536 in
theorem successors_fresh : keysFresh successors 0 = true := by decide +kernel

theorem keysFresh_unseen : ∀ {l : List (Nat × Flow)} {seen : Nat}, keysFresh l seen = true →
    ∀ p ∈ l, seen.testBit (p.1 - 0x400000) = false
  | [], _, _, _, mem => by cases mem
  | q :: ps, seen, ok, p, mem => by
    simp only [keysFresh, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨_, fresh⟩, rest⟩ := ok
    rcases List.mem_cons.mp mem with rfl | mem'
    · exact fresh
    · have bit := keysFresh_unseen rest p mem'
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at bit
      exact bit.1

theorem keysFresh_find : ∀ {l : List (Nat × Flow)} {seen : Nat}, keysFresh l seen = true →
    ∀ p ∈ l, l.find? (·.1 == p.1) = some p
  | [], _, _, _, mem => by cases mem
  | q :: ps, seen, ok, p, mem => by
    have ok' := ok
    simp only [keysFresh, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok'
    obtain ⟨⟨lo, _⟩, rest⟩ := ok'
    rcases List.mem_cons.mp mem with rfl | mem'
    · simp
    · have ne : q.1 ≠ p.1 := by
        intro eq
        have bit := keysFresh_unseen rest p mem'
        rw [← eq, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self,
          Bool.or_true] at bit
        cases bit
      simp [ne, keysFresh_find rest p mem']

theorem flowAt_of_mem {pc : Nat} {fl : Flow} (mem : (pc, fl) ∈ successors) :
    flowAt pc = some fl := by
  unfold flowAt
  rw [keysFresh_find successors_fresh _ mem]
  rfl

theorem flow_of_row {pc : BitVec 64} {k : StepKind} (mem : (pc, k) ∈ All.allEntries) :
    flowAt pc.toNat = some (flowOf pc.toNat k) := by
  apply flowAt_of_mem
  rw [measured]
  exact List.mem_map_of_mem (f := fun p : BitVec 64 × StepKind => (p.1.toNat, flowOf p.1.toNat p.2))
    mem

/-- A census CALL row: a direct or indirect CALL, its static target, and `callFn`. -/
theorem call_row {pc : BitVec 64} {n : Nat} {np : NextPC}
    (mem : (pc, StepKind.ord (.callPush n) np) ∈ All.allEntries) :
    ∃ t : BitVec 64, (np = .callDirect t ∨ np = .callIndirect t) ∧
      callTarget pc.toNat = some t.toNat ∧ callFn pc.toNat n t.toNat = true := by
  have ok : callRow pc.toNat n np = true := rowFn_of_mem mem
  have flow := flow_of_row mem
  cases np with
  | callDirect t => exact ⟨t, .inl rfl, by simp [callTarget, flow, flowOf], ok⟩
  | callIndirect t => exact ⟨t, .inr rfl, by simp [callTarget, flow, flowOf], ok⟩
  | fall _ | branch _ _ | rep _ | switch _ | ret => cases ok

/-- A live frame's CALL: its static target, `callFn`, and the continuation's PC. -/
theorem frame_fn {h s w} (inv : Invariant installed h s w) {f : CallFrame}
    (member : f ∈ callStack h) :
    ∃ t : Nat, callTarget (Sub.Pid1Stack.callPC f) = some t ∧
      callFn (Sub.Pid1Stack.callPC f) f.length t = true ∧
      f.continuation.toNat = Sub.Pid1Stack.callPC f + f.length := by
  obtain ⟨np, mem⟩ := Sub.Pid1Stack.frame_row inv member
  obtain ⟨t, _, target, ok⟩ := call_row mem
  obtain ⟨row, _⟩ := Sub.Pid1Stack.frame_callTop inv member
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin member
  obtain ⟨_, hiPC⟩ := LiveCryptoDF.reached_bounds (Sub.Pid1Stack.reached_of_call len)
  exact ⟨t.toNat, target, ok, Sub.Pid1Stack.cont_toNat row hiPC⟩

/-- The census row of a live frame's CALL: a measured CALL to the frame's static target, whose
continuation is `callPC f + f.length`. -/
theorem frame_flow {h s w} (inv : Invariant installed h s w) {f : CallFrame}
    (member : f ∈ callStack h) :
    ∃ t : Nat, callTarget (Sub.Pid1Stack.callPC f) = some t ∧
      (Sub.Pid1Stack.callPC f, Flow.call t (Sub.Pid1Stack.callPC f + f.length)) ∈ successors := by
  obtain ⟨np, mem⟩ := Sub.Pid1Stack.frame_row inv member
  obtain ⟨t, shape, target, _⟩ := call_row mem
  refine ⟨t.toNat, target, ?_⟩
  have m : (f.edge.before.RIP.toNat,
      flowOf f.edge.before.RIP.toNat (.ord (.callPush f.length) np)) ∈ successors := by
    rw [measured]
    exact List.mem_map_of_mem
      (f := fun p : BitVec 64 × StepKind => (p.1.toNat, flowOf p.1.toNat p.2)) mem
  rcases shape with rfl | rfl <;> exact m

/-! ## Helpers for one step -/

/-- The successors of a row that neither calls nor returns stay in its function. -/
theorem next_sameFn {h s u} {np : NextPC} (ss : StackAndSwitch h s) (active : Control.selected s)
    (next : np.Holds s u) (ok : nextFn s.RIP.toNat np = true) :
    sameFn s.RIP.toNat u.RIP.toNat = true := by
  cases np with
  | fall n => rw [next.1]; exact ok
  | branch tg fo =>
    obtain ⟨_, _, _, _, dest⟩ := next
    cases fo with
    | none =>
      rcases dest with d | ⟨f, bad, _⟩
      · rw [d]; exact ok
      · cases bad
    | some fl =>
      simp only [nextFn, Bool.and_eq_true] at ok
      rcases dest with d | ⟨f, same, d, _⟩
      · rw [d]; exact ok.1
      · cases same
        rw [d]; exact ok.2
  | rep fl =>
    rcases next.2.2.2 with d | d
    · rw [d]; simp [sameFn]
    · rw [d]; exact ok
  | switch j =>
    obtain ⟨hripJ, hbound⟩ := next
    have hlt : (j.index s).toNat < j.count := ss.switch.bound active j hripJ
    rw [(hbound hlt).1]
    exact List.all_eq_true.mp ok _ (List.mem_range.mpr hlt)
  | callDirect _ | callIndirect _ | ret => cases ok

/-- No live frame's CALL targets the entry stub. -/
theorem frame_not_entry {h s w} (inv : Invariant installed h s w) {f : CallFrame}
    (member : f ∈ callStack h) : callTarget (Sub.Pid1Stack.callPC f) ≠ some 0x400000 := by
  obtain ⟨t, target, ok, _⟩ := frame_fn inv member
  rw [target]
  intro eq
  cases Option.some.inj eq
  simp [callFn] at ok

/-- The function of the stack top moves along a successor that is not a CALL or a RET. -/
theorem fnAt_next {h s w} (inv : Invariant installed h s w) {pc t : Nat}
    (at_ : FnAt (callStack h) (fnOf pc)) (same : sameFn pc t = true) :
    FnAt (callStack h) (fnOf t) := by
  simp only [sameFn, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at same
  rcases same with eq | ⟨rfl, rfl⟩
  · rw [eq]; exact at_
  · cases cs : callStack h with
    | nil => show fnOf 0x400083 ∈ rootFns; decide
    | cons f tail =>
      rw [cs] at at_
      exact (frame_not_entry inv (cs ▸ List.mem_cons_self) at_).elim

/-- `FnTop` at a selected target: its only context is the visible one. -/
theorem FnTop.of_selected {h' : List Edge} {u : KernelState} (sel : Control.selected u)
    (top : ReleasePC.reached u.RIP.toNat = true → FnAt (callStack h') (fnOf u.RIP.toNat))
    (linked : FnLinked (callStack h')) : FnTop h' u := by
  refine ⟨fun ctx here reached => ?_, linked⟩
  rcases here with shown | ⟨task, entry, found, carries, rfl⟩
  · cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)
    exact top reached
  · exact (Sub.Pid1Stack.noCarries_of_selected sel found carries).elim

/-- `FnTop` at a selected source, for its visible context. -/
theorem FnTop.selected {h s} (old : FnTop h s) (sel : Control.selected s)
    (reached : ReleasePC.reached s.RIP.toNat = true) : FnAt (callStack h) (fnOf s.RIP.toNat) :=
  old.top _ (.inl (Control.activeContext sel.1 sel.2)) reached

/-! ## Boot and step -/

theorem FnTop.boot {b s} (loaded : sBoot installed gateElf b = some s) : FnTop [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  refine FnTop.of_selected sel (fun _ => ?_) trivial
  change fnOf s.RIP.toNat ∈ rootFns
  rw [bm.entry]
  decide

/-- A selected gate instruction, by its census row. -/
theorem fnTop_gate {h s w i u es} (inv : Invariant installed h s w) (ss : StackAndSwitch h s)
    (live : LiveFrames h s) (chain : Sub.Pid1Stack.Pid1Chain h s) (old : FnTop h s)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) :
    FnTop (h ++ [⟨s, .run i, u, es⟩]) u := by
  have reached := Census.gate_reached_of_gateInstruction gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have okF := rowFn_of_mem mem
  have atS := old.selected active reached
  cases kind with
  | sys =>
    obtain ⟨task, entry, found, phase, issued, _, _⟩ := spec
    have okR := List.all_eq_true.mp Sub.Pid1Stack.allEntries_rspOk _ mem
    simp only [Sub.Pid1Stack.entryRspOk, Bool.and_eq_true] at okR
    have csEq : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
      rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s, .run i, u, es⟩) okR.2]
      rfl
    have scrubNone : Control.scrubContext u = none := by
      simp [Control.scrubContext, found, phase, bind, Option.bind]
    refine ⟨fun ctx here _ => ?_, csEq ▸ old.linked⟩
    rw [csEq]
    rcases here with shown | ⟨t, e', f', c', rfl⟩
    · rw [scrubNone] at shown
      cases shown
    · cases Option.some.inj (found.symm.trans f')
      rw [phase] at c'
      rcases c' with eq | ⟨_, bad⟩ | ⟨_, bad⟩
      · cases eq
        have rip : (Pid1Prov.savedIssueContext entry).RIP = s.RIP := by
          change entry.returnPoint.rip - (2 : BitVec 64) = s.RIP
          rw [issued.ret]
          exact BitVec.add_sub_cancel _ _
        rw [rip]
        exact atS
      · cases bad
      · cases bad
  | ord se np =>
    obtain ⟨row, holds, next⟩ := spec
    have selU : Control.selected u :=
      ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
    cases se with
    | retPop =>
      have okT := List.all_eq_true.mp Sub.Pid1Stack.allEntries_topOk _ mem
      simp only [Sub.Pid1Stack.entryTopOk, Sub.Pid1Stack.rowTopOk, Bool.and_eq_true,
        beq_iff_eq] at okT
      obtain ⟨rfl, rt⟩ := okT
      have notPanic : panicTargets.contains (fnOf s.RIP.toNat) = false := by
        simpa [rowFn, retRow] using okF
      have at_ : Sub.Pid1Stack.TopAt (Sub.Pid1Stack.topSpec s.RIP.toNat) (callStack h)
          (stackPtr s).toNat := chain.visible _ (Control.activeContext active.1 active.2)
      unfold Sub.Pid1Stack.retTop at rt
      cases hT : Sub.Pid1Stack.topSpec s.RIP.toNat with
      | free => rw [hT] at rt; cases rt
      | empty => rw [hT] at rt; cases rt
      | offs ds =>
        rw [hT] at rt at_
        obtain ⟨f, tail, hcs, d, dm, slot⟩ := at_
        have d0 : d = 0 := by
          simp only [List.all_eq_true, beq_iff_eq] at rt
          exact rt d dm
        subst d0
        have hrsp : stackPtr s = f.slot := BitVec.eq_of_toNat_eq (by omega)
        have member : f ∈ callStack h := hcs ▸ List.mem_cons_self
        have topEq : stackTop s = f.continuation := (live f member).stackTop_eq active hrsp
        have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = tail := by
          rw [callStack_snoc, holds.2, hcs]
          rfl
        have urip : u.RIP = f.continuation := next.2.trans topEq
        obtain ⟨t, target, callOk, contEq⟩ := frame_fn inv member
        have atF : callTarget (Sub.Pid1Stack.callPC f) = some (fnOf s.RIP.toNat) := by
          rw [hcs] at atS
          exact atS
        have tEq : t = fnOf s.RIP.toNat := Option.some.inj (target.symm.trans atF)
        have contFn : fnOf f.continuation.toNat = fnOf (Sub.Pid1Stack.callPC f) := by
          simp only [callFn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at callOk
          rcases callOk.2 with same | panic
          · rw [contEq]
            exact same
          · rw [tEq, notPanic] at panic
            cases panic
        have linked : FnLinked (f :: tail) := hcs ▸ old.linked
        refine FnTop.of_selected selU (fun _ => ?_) ?_ <;> rw [csU]
        · rw [urip, contFn]
          exact linked.1
        · exact linked.2
    | callPush n =>
      obtain ⟨t, shape, target, callOk⟩ := call_row mem
      have urip : u.RIP = t := by
        rcases shape with rfl | rfl
        · exact next.1
        · exact next.1
      have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) =
          ⟨⟨s, .run i, u, es⟩, n⟩ :: callStack h := by
        rw [callStack_snoc, holds.2]
        rfl
      simp only [callFn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at callOk
      refine FnTop.of_selected selU (fun reachedU => ?_) ?_ <;> rw [csU]
      · change callTarget s.RIP.toNat = some (fnOf u.RIP.toNat)
        rw [urip] at reachedU ⊢
        rcases callOk.1.2 with no | fn
        · rw [no] at reachedU
          cases reachedU
        · rw [fn]
          exact target
      · exact ⟨atS, old.linked⟩
    | retireConst v =>
      have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := okF
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      have same := next_sameFn ss active next ok.2
      have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = [] := by
        rw [callStack_snoc, holds.2]
        rfl
      refine FnTop.of_selected selU (fun _ => ?_) ?_ <;> rw [csU]
      · change fnOf u.RIP.toNat ∈ rootFns
        rw [ok.1] at same
        simp only [sameFn, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at same
        rcases same with eq | ⟨bad, _⟩
        · rw [eq]
          decide
        · cases bad
      · trivial
    | keep | add _ | setConst _ | fromR12 =>
      have same := next_sameFn ss active next okF
      have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
        rw [callStack_snoc, holds.2]
        rfl
      refine FnTop.of_selected selU (fun _ => ?_) ?_ <;> rw [csU]
      · exact fnAt_next inv atS same
      · exact old.linked

/-- A selected step inside a live crypto call. -/
theorem fnTop_crypto {h s w i u es} (inv : Invariant installed h s w) (old : FnTop h s)
    (liveC : Control.LiveCrypto h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    FnTop (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨_, _, selU, stack⟩ := LiveCryptoDF.liveCrypto_step_stack inv liveC active step
  rcases stack with ⟨notR, _, keep⟩ | ⟨pre, e, suffix, im, ret, split, call, cs, cont, slot8,
    urip, ursp, _, lo, hi, pop⟩
  · have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
      rw [callStack_snoc, keep]
      rfl
    refine FnTop.of_selected selU (fun r => ?_) ?_
    · rw [notR] at r
      cases r
    · rw [csU]
      exact old.linked
  · have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack pre := by
      rw [callStack_snoc, pop, cs]
      rfl
    have linked : FnLinked (⟨e, 5⟩ :: callStack pre) := cs ▸ old.linked
    have retFn : fnOf ret = fnOf e.before.RIP.toNat := crypto_fn _ call.call
    have uN : u.RIP.toNat = ret := by
      rw [urip]
      simp [Nat.mod_eq_of_lt (by omega : ret < 2 ^ 64)]
    refine FnTop.of_selected selU (fun _ => ?_) ?_ <;> rw [csU]
    · rw [uN, retFn]
      exact linked.1
    · exact linked.2

/-- An edge that is not a selected PID-1 run. -/
theorem fnTop_nonOwn {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : FnTop h s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬Control.selected s) :
    FnTop (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  have csEq : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, keep]
    rfl
  refine ⟨fun ctx here reachedC => ?_, csEq ▸ old.linked⟩
  rw [csEq]
  rcases here with shown | ⟨task, entry, found, carries, rfl⟩
  · rcases frame.visible ctx shown with prev | ⟨oldT, entry, v, was, carries, rfl⟩
    · exact old.top ctx (.inl prev) reachedC
    · obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi was carries
      obtain ⟨reachedPc, small, fnEq⟩ := syscall_fn regs.row
      have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
        change entry.returnPoint.rip - (2 : BitVec 64) = pc
        rw [rip]
        exact BitVec.add_sub_cancel _ _
      have before := old.top _ (.inr ⟨oldT, entry, was, carries, rfl⟩)
        (by rw [issue]; exact reachedPc)
      rw [issue] at before
      have back : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
        rw [Census.syscallComplete_rip, rip]
        exact Sub.Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
      rw [back, fnEq]
      exact before
  · obtain ⟨oldT, was, c⟩ := frame.carries task entry found carries
    exact old.top _ (.inr ⟨oldT, entry, was, c, rfl⟩) reachedC

/-- `FnTop` across every accepted edge. -/
theorem fnTop_step {h s w d u es} (inv : Invariant installed h s w) (parts : Parts h s)
    (old : FnTop h s) (step : Engine.step P s d = .next u es) :
    FnTop (h ++ [⟨s, d, u, es⟩]) u := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · exact fnTop_gate inv parts.stack.toSS parts.liveFrames parts.frames.2.2.1 old active gate step
    · exact fnTop_crypto inv old liveC active step
  · exact fnTop_nonOwn inv parts.machine old step (fun i hd sel => own ⟨i, hd, sel⟩)

/-! ## Every source of the history -/

theorem fnTop_of_parts {h s w} (inv : Invariant installed h s w) (_parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) : FnTop h s := by
  have key : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → FnTop h s := by
    intro n
    induction n with
    | zero =>
      intro h s w len inv _
      cases hreach : inv.reached with
      | boot _ loaded => exact FnTop.boot loaded
      | snoc => simp at len
    | succ n ih =>
      intro h s w len inv past
      cases hreach : inv.reached with
      | boot _ loaded => exact FnTop.boot loaded
      | @snoc hist src d _ es _ step =>
        have short : hist.length ≤ n := by simp at len; omega
        obtain ⟨v, arch⟩ := inv.prefix hist.length ⟨src, d, s, es⟩ (by simp)
        have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
        have partsSrc : Parts hist src := past (pre := hist) (x := ⟨src, d, s, es⟩) (tail := []) rfl
        have pastSrc : ∀ {pre x tail}, hist = pre ++ x :: tail → Parts pre x.before :=
          fun {pre x tail} split => past (pre := pre) (x := x) (tail := tail ++ [⟨src, d, s, es⟩])
            (by rw [split]; simp)
        exact fnTop_step prior partsSrc (ih short prior pastSrc) step
  exact key h.length (Nat.le_refl _) inv past

/-- The consequence the engine reads at a RET: the function of PID 1's PC is the static target
of its top frame's CALL. -/
theorem fn_of_top {h s w f rest} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    {ctx} (here : Here s ctx) (reached : ReleasePC.reached ctx.RIP.toNat = true)
    (stack : callStack h = f :: rest) :
    callTarget (Sub.Pid1Stack.callPC f) = some (fnOf ctx.RIP.toNat) := by
  have top := (fnTop_of_parts inv parts past).top ctx here reached
  rw [stack] at top
  exact top

/-- At a RET: the measured row of the top frame's CALL is a CALL to the function of PID 1's PC,
returning to `callPC f + f.length`. -/
theorem top_frame_flow {h s w f rest} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    {ctx} (here : Here s ctx) (reached : ReleasePC.reached ctx.RIP.toNat = true)
    (stack : callStack h = f :: rest) :
    (Sub.Pid1Stack.callPC f,
      Flow.call (fnOf ctx.RIP.toNat) (Sub.Pid1Stack.callPC f + f.length)) ∈ successors := by
  obtain ⟨t, target, mem⟩ := frame_flow inv (stack ▸ List.mem_cons_self)
  have eq := fn_of_top inv parts past here reached stack
  rw [target] at eq
  cases Option.some.inj eq
  exact mem

/-- `top_frame_flow` at a selected source, for its visible context. -/
theorem selected_top_frame_flow {h s w f rest} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (active : Control.selected s) (reached : ReleasePC.reached s.RIP.toNat = true)
    (stack : callStack h = f :: rest) :
    (Sub.Pid1Stack.callPC f,
      Flow.call (fnOf s.RIP.toNat) (Sub.Pid1Stack.callPC f + f.length)) ∈ successors :=
  top_frame_flow inv parts past (.inl (Control.activeContext active.1 active.2)) reached stack

end Sub.Kept
end ProvableZdr.Gate.Proof
