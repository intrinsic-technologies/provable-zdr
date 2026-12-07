import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.TopTable

/-! # PID 1's top-slot chain

`Pid1Chain h s` holds three facts, all with respect to `callStack h`.
* The visible context and every saved syscall entry match the top-slot spec of their RIP
  (`TopOk`): no live frame at `.empty` PCs, and the top slot is `RSP + d` at `.offs ds` PCs.
* Consecutive frames are linked by the offsets of the lower frame's CALL PC (`Linked`).
* The bottom frame was pushed by an empty-stack CALL, at or below `0x44dff8`.

The empty-stack condition covers `gate_stop` after its retire at `0x400083`, so it covers the
panic path `0x4003f1` → `gate_stop` too. Its CALLs at `0x40008a`/`0x40008f` push on a fresh
stack, and its wipe of `[0x408000, 0x554728)` at `0x4000a7` runs with no live frame.

Consequence (`linked_bounds`): every live slot lies between the top slot and `0x44dff8`.

Step: each row follows `entryTopOk` (`allEntries_topOk`). A RET, or a crypto return, pops to the
continuation of its CALL, which admits the CALL's offsets (`callTopOk` on the frame's row). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census

namespace Sub.Pid1Stack

/-- A stack `cs` at `RSP = r` matches the spec `t`. -/
def TopAt : TopSpec → List CallFrame → Nat → Prop
  | .free, _, _ => True
  | .empty, cs, _ => cs = []
  | .offs ds, cs, r => ∃ f tail, cs = f :: tail ∧ ∃ d ∈ ds, f.slot.toNat = r + d

/-- A context matches the spec of its RIP. -/
def TopOk (cs : List CallFrame) (ctx : Machine.ThreadContext) : Prop :=
  TopAt (topSpec ctx.RIP.toNat) cs (ctx.get .rsp).toNat

/-- The PC of a frame's CALL. -/
abbrev callPC (f : CallFrame) : Nat := f.edge.before.RIP.toNat

/-- Consecutive frames are linked by the offsets of the CALL PC of the frame above; the bottom
frame comes from an empty-stack CALL and lies at or below `0x44dff8`. -/
def Linked : List CallFrame → Prop
  | [] => True
  | [f] => topSpec (callPC f) = .empty ∧ f.slot.toNat + 8 ≤ 0x44e000
  | f :: g :: t => (∃ ds, topSpec (callPC f) = .offs ds ∧ ∃ d ∈ ds,
      g.slot.toNat = f.slot.toNat + 8 + d) ∧ Linked (g :: t)

/-- PID 1's top-slot chain. -/
structure Pid1Chain (h : List Edge) (s : KernelState) : Prop where
  visible : ∀ ctx, Control.scrubContext s = some ctx → TopOk (callStack h) ctx
  syscalls : ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    ∀ v, TopOk (callStack h) (entry.complete v)
  linked : Linked (callStack h)

/-! ## The spec order and the chain -/

theorem TopAt.mono {a b : TopSpec} {cs : List CallFrame} {r : Nat} (le : a.le b = true)
    (at_ : TopAt a cs r) : TopAt b cs r := by
  cases b with
  | free => trivial
  | empty =>
    cases a with
    | empty => exact at_
    | free => cases le
    | offs _ => cases le
  | offs es =>
    cases a with
    | offs ds =>
      obtain ⟨f, tail, eq, d, mem, slot⟩ := at_
      simp only [TopSpec.le, List.all_eq_true, decide_eq_true_eq] at le
      exact ⟨f, tail, eq, d, le d mem, slot⟩
    | free => cases le
    | empty => cases le

theorem Linked.tail {f : CallFrame} {t : List CallFrame} (l : Linked (f :: t)) : Linked t := by
  cases t with
  | nil => trivial
  | cons g t => exact l.2

/-- Every live slot lies between the top slot and `0x44dff8`. -/
theorem linked_bounds : ∀ {f : CallFrame} {t : List CallFrame}, Linked (f :: t) →
    ∀ g ∈ f :: t, f.slot.toNat ≤ g.slot.toNat ∧ g.slot.toNat + 8 ≤ 0x44e000
  | f, [], l, g, mem => by
    simp only [List.mem_singleton] at mem
    subst mem
    exact ⟨Nat.le_refl _, l.2⟩
  | f, k :: t, l, g, mem => by
    obtain ⟨⟨ds, _, d, _, link⟩, rest⟩ := l
    have ih := linked_bounds rest
    rcases List.mem_cons.mp mem with rfl | mem'
    · exact ⟨Nat.le_refl _, by have := (ih k List.mem_cons_self).2; omega⟩
    · have := ih g mem'
      exact ⟨by omega, this.2⟩

/-- The spec at the continuation of a popped frame admits the rest of the stack. -/
theorem linked_pop {f : CallFrame} {t : List CallFrame} (l : Linked (f :: t)) :
    TopAt (topSpec (callPC f)) t (f.slot.toNat + 8) := by
  cases t with
  | nil => rw [l.1]; rfl
  | cons g t =>
    obtain ⟨⟨ds, spec, d, mem, link⟩, _⟩ := l
    rw [spec]
    exact ⟨g, t, rfl, d, mem, link⟩

/-! ## The CALL row of a live frame -/

/-- A live frame's CALL row is a census `callPush` row of the frame's length. -/
theorem frame_row {h s w} (inv : Invariant installed h s w) {f : CallFrame}
    (member : f ∈ callStack h) :
    ∃ np, (f.edge.before.RIP, StepKind.ord (.callPush f.length) np) ∈ All.allEntries := by
  obtain ⟨origin, i, dec, sel, ord, len⟩ := callStack_origin member
  obtain ⟨pre, tail, split⟩ := List.append_of_mem origin
  obtain ⟨v, src⟩ := inv.prefix pre.length f.edge (by simp [split])
  have before : Invariant installed pre f.edge.before v := by simpa [split] using src
  have step := reached_edge_step inv.reached origin
  rw [dec] at step
  obtain ⟨kind, mem, spec⟩ := All.stepSpec_of_reached (reached_of_call len)
  have ok := List.all_eq_true.mp allEntries_rspOk _ mem
  have pushed := stackChange_call (es := f.edge.events) sel ord len
  cases kind with
  | sys =>
    simp only [entryRspOk, Bool.and_eq_true] at ok
    have keeps := ok.2
    simp only [gateKeepsFrames, Bool.and_eq_true, Option.isNone_iff_eq_none] at keeps
    rw [keeps.1.2] at len
    cases len
  | ord se np =>
    have holds := (spec before sel rfl step).2.1
    cases se with
    | callPush n =>
      rw [holds.2] at pushed
      cases pushed
      exact ⟨np, mem⟩
    | keep | add _ | setConst _ | fromR12 | retireConst _ | retPop =>
      rw [holds.2] at pushed
      cases pushed

/-- A live frame's CALL row passes `callRowOk` and `callTopOk`. -/
theorem frame_callTop {h s w} (inv : Invariant installed h s w) {f : CallFrame}
    (member : f ∈ callStack h) :
    callRowOk (callPC f) f.length = true ∧ callTopOk (callPC f) f.length = true := by
  obtain ⟨np, mem⟩ := frame_row inv member
  have ok := List.all_eq_true.mp allEntries_rspOk _ mem
  have top := List.all_eq_true.mp allEntries_topOk _ mem
  simp only [entryRspOk, seOk, Bool.and_eq_true] at ok
  simp only [entryTopOk, rowTopOk, Bool.and_eq_true] at top
  exact ⟨ok.1.1, top.1⟩

/-- A frame's continuation is its CALL PC plus its length. -/
theorem cont_toNat {f : CallFrame} (row : callRowOk (callPC f) f.length = true)
    (hiPC : callPC f < 0x407000) : f.continuation.toNat = callPC f + f.length := by
  simp only [callRowOk, Bool.and_eq_true, decide_eq_true_eq] at row
  obtain ⟨⟨⟨⟨⟨small, _⟩, _⟩, _⟩, _⟩, _⟩ := row
  have hi : f.edge.before.RIP.toNat < 0x407000 := hiPC
  unfold CallFrame.continuation
  exact add_toNat (pc := f.edge.before.RIP) (n := f.length) (by omega)

/-- After popping a live frame `f` with `RSP = f.slot + 8` at its continuation, the rest of the
stack matches the continuation's spec. -/
theorem pop_top {h s w} (inv : Invariant installed h s w) {f : CallFrame} {t : List CallFrame}
    (cs : callStack h = f :: t) (l : Linked (f :: t)) :
    TopAt (topSpec f.continuation.toNat) t (f.slot + 8).toNat := by
  have member : f ∈ callStack h := cs ▸ List.mem_cons_self
  obtain ⟨row, top⟩ := frame_callTop inv member
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin member
  obtain ⟨_, hiPC⟩ := LiveCryptoDF.reached_bounds (reached_of_call len)
  have bound := (linked_bounds l f List.mem_cons_self).2
  have eight : (f.slot + 8).toNat = f.slot.toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  rw [cont_toNat row hiPC, eight]
  simp only [callTopOk, Bool.and_eq_true] at top
  exact TopAt.mono top.1.2 (linked_pop l)


/-! ## One row's stack effect -/

theorem mapOffs_mem {g : Nat → Option Nat} : ∀ {ds es : List Nat}, mapOffs g ds = some es →
    ∀ d ∈ ds, ∃ e ∈ es, g d = some e
  | [], _, _, d, mem => by cases mem
  | d0 :: ds, es, eq, d, mem => by
    simp only [mapOffs] at eq
    split at eq
    · rename_i e es' ge rest
      obtain rfl := Option.some.inj eq
      rcases List.mem_cons.mp mem with rfl | mem'
      · exact ⟨e, List.mem_cons_self, ge⟩
      · obtain ⟨e', m', g'⟩ := mapOffs_mem rest d mem'
        exact ⟨e', List.mem_cons_of_mem _ m', g'⟩
    · cases eq

theorem sub8_toNat {x : BitVec 64} (lo : 8 ≤ x.toNat) : (x - 8).toNat = x.toNat - 8 := by
  rw [BitVec.toNat_sub, show (8 : BitVec 64).toNat = 8 from rfl]
  have := x.isLt
  omega

/-- The stack after one non-RET row matches the row's next spec. -/
theorem stepTop_sound {pc : Nat} {se : StackEffect} {t : TopSpec} {s u : KernelState} {i es}
    {cs : List CallFrame} (st : stepTop pc se = some t)
    (at_ : TopAt (topSpec pc) cs (stackPtr s).toNat)
    (inS : (rspIn pc).1 ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat ≤ (rspIn pc).2)
    (holds : se.Holds s u i es) (r12 : se = .fromR12 → s.regValue .r12 = 0x44bf90)
    (rowOk : ∀ n, se = .callPush n → callRowOk pc n = true) :
    TopAt t (adjustStack cs (stackChange ⟨s, .run i, u, es⟩)) (stackPtr u).toNat := by
  unfold stepTop at st
  cases hT : topSpec pc with
  | free =>
    rw [hT] at st
    simp only [Bool.and_eq_true, beq_iff_eq] at st
    split at st
    · rename_i c
      obtain ⟨_, rfl⟩ := c
      obtain rfl := Option.some.inj st
      rw [holds.2]
      rfl
    · cases st
  | empty =>
    rw [hT] at st
    rw [hT] at at_
    change cs = [] at at_
    subst at_
    cases se with
    | callPush n =>
      obtain rfl := Option.some.inj st
      rw [holds.2]
      refine ⟨_, [], rfl, 0, List.mem_singleton_self _, ?_⟩
      change (stackPtr s - 8).toNat = (stackPtr u).toNat + 0
      rw [holds.1]
      rfl
    | keep | add _ | setConst _ =>
      obtain rfl := Option.some.inj st
      rw [holds.2]
      rfl
    | retPop | fromR12 | retireConst _ => cases st
  | offs ds =>
    rw [hT] at st
    rw [hT] at at_
    obtain ⟨f, tail, rfl, d, dm, slot⟩ := at_
    cases se with
    | keep =>
      obtain rfl := Option.some.inj st
      rw [holds.2, holds.1]
      exact ⟨f, tail, rfl, d, dm, slot⟩
    | add δ =>
      simp only at st
      split at st
      · rename_i ok
        cases m : mapOffs (addOff δ.toNat) ds with
        | none => rw [m] at st; cases st
        | some es' =>
          rw [m] at st
          obtain rfl := Option.some.inj st
          obtain ⟨e, em, ge⟩ := mapOffs_mem m d dm
          rw [holds.2]
          refine ⟨f, tail, rfl, e, em, ?_⟩
          rw [holds.1, slot, BitVec.toNat_add]
          have := (stackPtr s).isLt
          have := δ.isLt
          unfold addOff at ge
          unfold addOk at ok
          split at ge <;> split at ok
          · split at ge
            · obtain rfl := Option.some.inj ge
              simp only [decide_eq_true_eq] at ok
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            · cases ge
          · omega
          · omega
          · obtain rfl := Option.some.inj ge
            simp only [decide_eq_true_eq] at ok
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
      · cases st
    | setConst c =>
      simp only at st
      cases r : rspRange pc with
      | none => rw [r] at st; cases st
      | some xy =>
        obtain ⟨x, y⟩ := xy
        rw [r] at st
        simp only at st
        split at st
        · rename_i xyEq
          have hxy : x = y := beq_iff_eq.mp xyEq
          subst hxy
          cases m : mapOffs (setOff x c.toNat) ds with
          | none => rw [m] at st; cases st
          | some es' =>
            rw [m] at st
            obtain rfl := Option.some.inj st
            obtain ⟨e, em, ge⟩ := mapOffs_mem m d dm
            rw [holds.2]
            refine ⟨f, tail, rfl, e, em, ?_⟩
            have inS' : (stackPtr s).toNat = x := by
              unfold rspIn at inS
              rw [r] at inS
              simp only [Option.getD_some] at inS
              omega
            unfold setOff at ge
            split at ge
            · obtain rfl := Option.some.inj ge
              rw [holds.1, slot]
              omega
            · cases ge
        · cases st
    | fromR12 =>
      simp only at st
      cases r : rspRange pc with
      | none => rw [r] at st; cases st
      | some xy =>
        obtain ⟨x, y⟩ := xy
        rw [r] at st
        simp only at st
        split at st
        · rename_i xyEq
          simp only [Bool.and_eq_true, beq_iff_eq] at xyEq
          obtain ⟨hxy, _⟩ := xyEq
          subst hxy
          cases m : mapOffs (setOff x 0x44bf90) ds with
          | none => rw [m] at st; cases st
          | some es' =>
            rw [m] at st
            obtain rfl := Option.some.inj st
            obtain ⟨e, em, ge⟩ := mapOffs_mem m d dm
            rw [holds.2]
            refine ⟨f, tail, rfl, e, em, ?_⟩
            have inS' : (stackPtr s).toNat = x := by
              unfold rspIn at inS
              rw [r] at inS
              simp only [Option.getD_some] at inS
              omega
            unfold setOff at ge
            split at ge
            · obtain rfl := Option.some.inj ge
              rw [holds.1, r12 rfl, slot]
              rw [show (0x44bf90 : BitVec 64).toNat = 0x44bf90 from rfl]
              omega
            · cases ge
        · cases st
    | callPush n =>
      obtain rfl := Option.some.inj st
      rw [holds.2]
      refine ⟨_, f :: tail, rfl, 0, List.mem_singleton_self _, ?_⟩
      change (stackPtr s - 8).toNat = (stackPtr u).toNat + 0
      rw [holds.1]
      rfl
    | retPop | retireConst _ => cases st

/-- The chain after one non-RET row. -/
theorem linked_step {pc : Nat} {se : StackEffect} {s u : KernelState} {i es}
    {cs : List CallFrame} (pcEq : s.RIP.toNat = pc) (link : Linked cs)
    (at_ : TopAt (topSpec pc) cs (stackPtr s).toNat)
    (inS : (rspIn pc).1 ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat ≤ (rspIn pc).2)
    (holds : se.Holds s u i es) (notRet : se ≠ .retPop)
    (rowOk : ∀ n, se = .callPush n → callRowOk pc n = true ∧ callTopOk pc n = true) :
    Linked (adjustStack cs (stackChange ⟨s, .run i, u, es⟩)) := by
  cases se with
  | keep | add _ | setConst _ | fromR12 => rw [holds.2]; exact link
  | retireConst _ => rw [holds.2]; trivial
  | retPop => exact absurd rfl notRet
  | callPush n =>
    rw [holds.2]
    obtain ⟨row, top⟩ := rowOk n rfl
    simp only [callRowOk, Bool.and_eq_true, decide_eq_true_eq] at row
    obtain ⟨⟨⟨⟨⟨_, lo8⟩, _⟩, _⟩, _⟩, _⟩ := row
    have slotN : (pushAddr s).toNat = (stackPtr s).toNat - 8 := sub8_toNat (by omega)
    have cpc : callPC ⟨⟨s, .run i, u, es⟩, n⟩ = pc := pcEq
    simp only [callTopOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
      decide_eq_true_eq] at top
    obtain ⟨⟨notFree, _⟩, emptyOk⟩ := top
    cases hT : topSpec pc with
    | free => exact absurd hT notFree
    | empty =>
      rw [hT] at at_
      change cs = [] at at_
      subst at_
      have hi : (stackPtr s).toNat ≤ 0x44e000 := by
        rcases emptyOk with bad | ok
        · exact absurd hT bad
        · omega
      refine ⟨by rw [cpc, hT], ?_⟩
      change (pushAddr s).toNat + 8 ≤ 0x44e000
      omega
    | offs ds =>
      rw [hT] at at_
      obtain ⟨g, t, rfl, d, dm, slot⟩ := at_
      refine ⟨⟨ds, by rw [cpc, hT], d, dm, ?_⟩, link⟩
      change g.slot.toNat = (pushAddr s).toNat + 8 + d
      omega

/-! ## Boot and step -/

theorem Pid1Chain.boot {b s} (loaded : sBoot installed gateElf b = some s) : Pid1Chain [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  refine ⟨fun ctx shown => ?_, fun task entry found carries => ?_, trivial⟩
  · cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)
    have rip : (Machine.ThreadContext.capture s).RIP.toNat = 0x400000 := by
      change s.RIP.toNat = _
      rw [bm.entry]
      rfl
    unfold TopOk
    rw [rip, topSpec_400000]
    rfl
  · exact (noCarries_of_selected sel found carries).elim

/-- The chain from facts about the new call stack at a selected target. -/
theorem Pid1Chain.of_selected {cs : List Edge} {u : KernelState} {stack : List CallFrame}
    (sel : Control.selected u) (eq : callStack cs = stack)
    (top : TopOk stack (Machine.ThreadContext.capture u)) (link : Linked stack) :
    Pid1Chain cs u := by
  subst eq
  refine ⟨fun ctx shown => ?_, fun _ _ found carries => (noCarries_of_selected sel found carries).elim, link⟩
  cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)
  exact top

/-- The successors of a row admit its next spec. -/
theorem nextTop_target {h s : _} {u : KernelState} {np : NextPC} {t : TopSpec}
    (ss : StackAndSwitch h s) (active : Control.selected s) (next : np.Holds s u)
    (ok : nextTop t s.RIP.toNat np = true) : succTop t u.RIP.toNat = true := by
  cases np with
  | fall n => rw [next.1]; exact ok
  | callDirect n => rw [next.1]; exact ok
  | callIndirect n => rw [next.1]; exact ok
  | branch tg fo =>
    obtain ⟨_, _, _, _, dest⟩ := next
    cases fo with
    | none =>
      rcases dest with d | ⟨f, bad, _⟩
      · rw [d]; exact ok
      · cases bad
    | some fl =>
      simp only [nextTop, Bool.and_eq_true] at ok
      rcases dest with d | ⟨f, same, d, _⟩
      · rw [d]; exact ok.1
      · cases same
        rw [d]; exact ok.2
  | rep fl =>
    simp only [nextTop, Bool.and_eq_true] at ok
    rcases next.2.2.2 with d | d
    · rw [d]; exact ok.1
    · rw [d]; exact ok.2
  | switch j =>
    obtain ⟨hripJ, hbound⟩ := next
    have hlt : (j.index s).toNat < j.count := ss.switch.bound active j hripJ
    rw [(hbound hlt).1]
    exact List.all_eq_true.mp ok _ (List.mem_range.mpr hlt)
  | ret => cases ok

/-- A popped live frame: the target at its continuation with `RSP = slot + 8`. -/
theorem pop_target {h s w} {e : Edge} {u : KernelState} (inv : Invariant installed h s w)
    (old : Pid1Chain h s) {f : CallFrame} {t : List CallFrame} (cs : callStack h = f :: t)
    (csU : callStack (h ++ [e]) = t) (selU : Control.selected u)
    (rip : u.RIP = f.continuation) (rsp : stackPtr u = f.slot + 8) :
    Pid1Chain (h ++ [e]) u := by
  have link : Linked (f :: t) := cs ▸ old.linked
  refine .of_selected selU csU ?_ link.tail
  unfold TopOk
  change TopAt (topSpec u.RIP.toNat) t (stackPtr u).toNat
  rw [rip, rsp]
  exact pop_top inv cs link

theorem stepTop_fromR12 {pc : Nat} {t : TopSpec} (st : stepTop pc .fromR12 = some t) :
    pc = 0x400025 := by
  unfold stepTop at st
  cases hT : topSpec pc with
  | free =>
    rw [hT] at st
    simp only [Bool.and_eq_true, beq_iff_eq] at st
    split at st
    · rename_i c
      cases c.2
    · cases st
  | empty => rw [hT] at st; cases st
  | offs ds =>
    rw [hT] at st
    simp only at st
    cases r : rspRange pc with
    | none => rw [r] at st; cases st
    | some xy =>
      obtain ⟨x, y⟩ := xy
      rw [r] at st
      simp only at st
      split at st
      · rename_i c
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        exact c.2
      · cases st

/-- The chain from facts about the new call stack. -/
theorem Pid1Chain.of_stack {cs : List Edge} {u : KernelState} {stack : List CallFrame}
    (eq : callStack cs = stack)
    (visible : ∀ ctx, Control.scrubContext u = some ctx → TopOk stack ctx)
    (syscalls : ∀ task entry, u.external.task? pid1 = some task →
      Coverage.Carries task.phase entry → ∀ v, TopOk stack (entry.complete v))
    (link : Linked stack) : Pid1Chain cs u := by
  subst eq
  exact ⟨visible, syscalls, link⟩

/-- A selected gate row other than RET. -/
theorem chain_ord {h s i u es} {se : StackEffect} {np : NextPC}
    (ss : StackAndSwitch h s) (old : Pid1Chain h s) (rspB : Pid1RspBounds h s)
    (active : Control.selected s) (holds : se.Holds s u i es) (next : np.Holds s u)
    (selU : Control.selected u) (notRet : se ≠ .retPop)
    (row : rowTopOk s.RIP.toNat se np = true)
    (rowRsp : ∀ n, se = .callPush n → callRowOk s.RIP.toNat n = true) :
    Pid1Chain (h ++ [⟨s, .run i, u, es⟩]) u := by
  have shownS := Control.activeContext active.1 active.2
  have at_ : TopAt (topSpec s.RIP.toNat) (callStack h) (stackPtr s).toNat := old.visible _ shownS
  obtain ⟨okS, topS⟩ := rspB.visible _ shownS
  have inS := rspIn_ctx okS
  have parts : (∀ n, se = .callPush n → callTopOk s.RIP.toNat n = true) ∧
      ∃ t, stepTop s.RIP.toNat se = some t ∧ nextTop t s.RIP.toNat np = true := by
    cases se with
    | retPop => exact absurd rfl notRet
    | callPush n =>
      simp only [rowTopOk, Bool.and_eq_true] at row
      obtain ⟨c, r⟩ := row
      refine ⟨fun m hm => (by cases hm; exact c), ?_⟩
      split at r
      · cases r
      · exact ⟨_, by assumption, r⟩
    | keep | add _ | setConst _ | fromR12 | retireConst _ =>
      simp only [rowTopOk, Bool.true_and] at row
      refine ⟨fun m hm => (by cases hm), ?_⟩
      split at row
      · cases row
      · exact ⟨_, by assumption, row⟩
  obtain ⟨callOk, t, st, nt⟩ := parts
  have r12 : se = .fromR12 → s.regValue .r12 = 0x44bf90 := by
    intro hse
    subst hse
    exact r12_at_400025 (ss.visible _ shownS) topS (stepTop_fromR12 st)
  apply Pid1Chain.of_selected selU (callStack_snoc _ _)
  · unfold TopOk
    exact TopAt.mono (nextTop_target ss active next nt)
      (stepTop_sound st at_ inS holds r12 rowRsp)
  · exact linked_step rfl old.linked at_ inS holds notRet (fun n hn => ⟨rowRsp n hn, callOk n hn⟩)

/-- A selected gate RET. -/
theorem chain_ret {h s w i u es} (inv : Invariant installed h s w) (live : LiveFrames h s)
    (old : Pid1Chain h s) (active : Control.selected s)
    (holds : StackEffect.retPop.Holds s u i es) (next : NextPC.ret.Holds s u)
    (selU : Control.selected u) (rt : retTop s.RIP.toNat = true) :
    Pid1Chain (h ++ [⟨s, .run i, u, es⟩]) u := by
  have shownS := Control.activeContext active.1 active.2
  have at_ : TopAt (topSpec s.RIP.toNat) (callStack h) (stackPtr s).toNat := old.visible _ shownS
  unfold retTop at rt
  cases hT : topSpec s.RIP.toNat with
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
    have mem : f ∈ callStack h := hcs ▸ List.mem_cons_self
    have top : stackTop s = f.continuation := (live f mem).stackTop_eq active hrsp
    have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = tail := by
      rw [callStack_snoc, holds.2, hcs]
      rfl
    exact pop_target inv old hcs csU selU (next.2.trans top) (by rw [holds.1, hrsp])

/-- A selected step inside a live crypto call. -/
theorem chain_crypto {h s w i u es} (inv : Invariant installed h s w) (old : Pid1Chain h s)
    (liveC : Control.LiveCrypto h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    Pid1Chain (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨_, _, selU, stack⟩ := LiveCryptoDF.liveCrypto_step_stack inv liveC active step
  rcases stack with ⟨_, outside, keep⟩ | ⟨pre, e, suffix, im, ret, split, call, cs, cont, slot8,
    urip, ursp, _, lo, hi, pop⟩
  · have free : topSpec u.RIP.toNat = .free := by
      unfold topSpec
      rw [if_neg (by omega)]
    apply Pid1Chain.of_selected selU (by rw [callStack_snoc, keep])
    · unfold TopOk
      change TopAt (topSpec u.RIP.toNat) _ _
      rw [free]
      trivial
    · exact old.linked
  · have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack pre := by
      rw [callStack_snoc, pop, cs]
      rfl
    exact pop_target inv old cs csU selU (by rw [urip, ← cont])
      (by change u.regValue .rsp = _; rw [ursp, ← slot8])

/-- An edge that is not a selected PID-1 run. -/
theorem chain_nonOwn {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : Pid1Chain h s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬Control.selected s) :
    Pid1Chain (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := Census.nonPid1Frame_step handlers inv mi step notOwn
  have csEq : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, keep]
    rfl
  refine .of_stack csEq (fun ctx shown => ?_) (fun task entry found carries => ?_) old.linked
  · rcases frame.visible ctx shown with prev | ⟨oldT, entry, v, was, carries, rfl⟩
    · exact old.visible ctx prev
    · exact old.syscalls oldT entry was carries v
  · obtain ⟨oldT, was, c⟩ := frame.carries task entry found carries
    exact old.syscalls oldT entry was c

/-- A selected gate instruction, by its census row. -/
theorem chain_gate {h s w i u es} (inv : Invariant installed h s w) (ss : StackAndSwitch h s)
    (live : LiveFrames h s) (old : Pid1Chain h s) (rspB : Pid1RspBounds h s)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) :
    Pid1Chain (h ++ [⟨s, .run i, u, es⟩]) u := by
  have reached := Census.gate_reached_of_gateInstruction gate
  obtain ⟨_, hiPC⟩ := LiveCryptoDF.reached_bounds reached
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have okR := List.all_eq_true.mp allEntries_rspOk _ mem
  have okT := List.all_eq_true.mp allEntries_topOk _ mem
  have shownS := Control.activeContext active.1 active.2
  cases kind with
  | sys =>
    obtain ⟨task, entry, found, phase, issued, rspE, _⟩ := spec
    simp only [entryRspOk, Bool.and_eq_true] at okR
    simp only [entryTopOk, Bool.and_eq_true] at okT
    have csEq : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
      rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s, .run i, u, es⟩) okR.2]
      rfl
    have scrubNone : Control.scrubContext u = none := by
      simp [Control.scrubContext, found, phase, bind, Option.bind]
    refine .of_stack csEq (fun ctx shown => by rw [scrubNone] at shown; cases shown)
      (fun t e' f' c' v => ?_) old.linked
    cases Option.some.inj (found.symm.trans f')
    rw [phase] at c'
    rcases c' with eq | ⟨_, bad⟩ | ⟨_, bad⟩
    · cases eq
      have ret2 : (entry.complete v).RIP.toNat = s.RIP.toNat + 2 := by
        rw [Census.syscallComplete_rip, issued.ret]
        exact add_toNat (pc := s.RIP) (n := 2) (by omega)
      unfold TopOk
      rw [ret2, Census.syscallComplete_rsp, rspE]
      exact TopAt.mono okT.2 (old.visible _ shownS)
    · cases bad
    · cases bad
  | ord se np =>
    obtain ⟨row, holds, next⟩ := spec
    have selU : Control.selected u :=
      ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
    simp only [entryTopOk] at okT
    cases se with
    | retPop =>
      simp only [rowTopOk, Bool.and_eq_true, beq_iff_eq] at okT
      obtain ⟨rfl, rt⟩ := okT
      exact chain_ret inv live old active holds next selU rt
    | callPush n =>
      simp only [entryRspOk, seOk, Bool.and_eq_true] at okR
      exact chain_ord ss old rspB active holds next selU (by intro c; cases c) okT
        (fun m hm => by cases hm; exact okR.1.1)
    | keep | add _ | setConst _ | fromR12 | retireConst _ =>
      exact chain_ord ss old rspB active holds next selU (by intro c; cases c) okT
        (fun m hm => by cases hm)

/-- `Pid1Chain` across every accepted edge. -/
theorem pid1Chain_step {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (ss : StackAndSwitch h s) (live : LiveFrames h s) (old : Pid1Chain h s)
    (rspB : Pid1RspBounds h s) (step : Engine.step P s d = .next u es) :
    Pid1Chain (h ++ [⟨s, d, u, es⟩]) u := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · exact chain_gate inv ss live old rspB active gate step
    · exact chain_crypto inv old liveC active step
  · exact chain_nonOwn inv mi old step (fun i hd sel => own ⟨i, hd, sel⟩)

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof
