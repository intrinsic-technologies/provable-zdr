import ProvableZdr.Gate.Proof.Sub.Kept.Check
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Edges
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Contracts.Cleanup.ScrubFrame

/-! # One edge of the "kept since" engine

The facts `Sub/Kept/Engine.lean` uses at one edge:
* PID 1 has at most one context at a state (`Here.unique`);
* `Row.Since` extends along an edge that keeps the registers and the bytes, starts at a context
  on the row and is not an anchor step (`Row.Since.extend`), and starts at an anchor step
  (`Row.Since.anchor`);
* the registers and the bytes across PID 1's own gate instruction at a live position
  (`own_regs`, `own_bytes`), across a step inside a crypto call (`crypto_step`) and across an edge
  on which PID 1 does not run (`nonOwn_bytes`, exported as `peer_step_bytes`);
* the measured successors of a row (`next_step`, `ret_target`, `row_mem`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.Kept

/-! ## PID 1's contexts -/

theorem scrub_phase {s : KernelState} {ctx : ThreadContext}
    (shown : Control.scrubContext s = some ctx) :
    ∃ t, s.external.task? pid1 = some t ∧ (t.phase = .user ∨ t.phase = .parked ctx) := by
  cases h : s.external.task? pid1 with
  | none => simp [Control.scrubContext, h] at shown
  | some t =>
    cases ph : t.phase with
    | user => exact ⟨t, rfl, .inl ph⟩
    | parked held =>
      have eq : held = ctx := by
        simpa [Control.scrubContext, h, ph, bind, Option.bind, pure] using shown
      exact ⟨t, rfl, .inr (eq ▸ ph)⟩
    | _ => simp [Control.scrubContext, h, ph, bind, Option.bind] at shown

theorem not_carries_of_shown {s : KernelState} {ctx : ThreadContext} {task : Task}
    {entry : SyscallEntry} (shown : Control.scrubContext s = some ctx)
    (found : s.external.task? pid1 = some task) : ¬ Coverage.Carries task.phase entry := by
  obtain ⟨t, f, ph⟩ := scrub_phase shown
  cases Option.some.inj (found.symm.trans f)
  intro c
  rcases c with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rcases ph with p | p <;> rw [p] at e <;> cases e

theorem carries_inj {p : Task.Phase} {e1 e2 : SyscallEntry} (c1 : Coverage.Carries p e1)
    (c2 : Coverage.Carries p e2) : e1 = e2 := by
  rcases c1 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases c2 with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
    (cases h <;> rfl)

/-- PID 1 has at most one context. -/
theorem Here.unique {s : KernelState} {c1 c2 : ThreadContext} (h1 : Here s c1) (h2 : Here s c2) :
    c1 = c2 := by
  rcases h1 with s1 | ⟨t1, e1, f1, k1, rfl⟩ <;> rcases h2 with s2 | ⟨t2, e2, f2, k2, rfl⟩
  · exact Option.some.inj (s1.symm.trans s2)
  · exact (not_carries_of_shown s1 f2 k2).elim
  · exact (not_carries_of_shown s2 f1 k1).elim
  · cases Option.some.inj (f1.symm.trans f2)
    rw [carries_inj k1 k2]

theorem here_capture {s : KernelState} (sel : Control.selected s) :
    Here s (ThreadContext.capture s) :=
  .inl (Control.activeContext sel.1 sel.2)

theorem here_selected {s : KernelState} {ctx : ThreadContext} (sel : Control.selected s)
    (here : Here s ctx) : ctx = ThreadContext.capture s :=
  Here.unique here (here_capture sel)

theorem pending_phase {k : KernelData} {tid : Tid} (c : KernelData.PendingSyscall k tid) :
    c.task.phase = .syscall c.entry := by
  have valid := c.pending
  change c.task.phase.syscallEntry?.isSome = true at valid
  cases h : c.task.phase <;> simp [h, Task.Phase.syscallEntry?] at valid
  simp [KernelData.PendingSyscall.entry, h, Task.Phase.syscallEntry?]

/-! ## Histories -/

theorem nil_or_snoc {α : Type _} : ∀ (l : List α), l = [] ∨ ∃ p x, l = p ++ [x]
  | [] => .inl rfl
  | a :: xs =>
    match nil_or_snoc xs with
    | .inl h => .inr ⟨[], a, by rw [h]; rfl⟩
    | .inr ⟨p, x, h⟩ => .inr ⟨a :: p, x, by rw [h]; rfl⟩

theorem snoc_split {α : Type _} {rest pre post : List α} {x y : α}
    (eq : rest ++ [x] = pre ++ y :: post) :
    (∃ post', rest = pre ++ y :: post' ∧ post = post' ++ [x]) ∨ (rest = pre ∧ y = x ∧ post = []) := by
  rcases nil_or_snoc post with rfl | ⟨post', z, rfl⟩
  · obtain ⟨r1, r2⟩ := List.append_inj' eq rfl
    exact .inr ⟨r1, (List.cons.inj r2).1.symm, rfl⟩
  · have eq' : rest ++ [x] = (pre ++ y :: post') ++ [z] := by rw [eq]; simp
    obtain ⟨r1, r2⟩ := List.append_inj' eq' rfl
    cases (List.cons.inj r2).1
    exact .inl ⟨post', r1, rfl⟩

/-! ## `Row.Since` along one edge -/

theorem Row.Since.extend {r : Row} {h : List Edge} {s u : KernelState} {d : Decision}
    {es : List Event} {val val' : X86.Syntax.Reg → BitVec 64} (since : r.Since h s val)
    (regs : ∀ reg ∈ r.regs, val' reg = val reg)
    (bytes : ∀ a, r.Q a → Control.gateByte u a = Control.gateByte s a)
    (stay : ∀ ctx', Here s ctx' → ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan h ctx' p)
    (last : ∀ j, d = .run j → Control.selected s → ¬ r.Anchored h ⟨s, d, u, es⟩) :
    r.Since (h ++ [⟨s, d, u, es⟩]) u val' := by
  obtain ⟨h0, e0, w0, rest, i, split, inv0, dec, sel, anch, rg, bt, st, la⟩ := since
  refine ⟨h0, e0, w0, rest ++ [⟨s, d, u, es⟩], i, by rw [split]; simp, inv0, dec, sel, anch,
    fun reg m => (regs reg m).trans (rg reg m), fun a q => (bytes a q).trans (bt a q), ?_, ?_⟩
  · intro pre x post eq ctx' here reached
    rcases snoc_split eq with ⟨post', eq', -⟩ | ⟨rfl, rfl, -⟩
    · exact st pre x post' eq' ctx' here reached
    · exact split ▸ stay ctx' here reached
  · intro pre x post j eq dj selx
    rcases snoc_split eq with ⟨post', eq', -⟩ | ⟨rfl, rfl, -⟩
    · exact la pre x post' j eq' dj selx
    · exact split ▸ last j dj selx

theorem Row.Since.anchor {r : Row} {h : List Edge} {s u : KernelState} {w : Cursor}
    {i : StepInputs} {es : List Event} {val' : X86.Syntax.Reg → BitVec 64}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (anch : r.Anchored h ⟨s, .run i, u, es⟩) (regs : ∀ reg ∈ r.regs, val' reg = u.regValue reg) :
    r.Since (h ++ [⟨s, .run i, u, es⟩]) u val' :=
  ⟨h, ⟨s, .run i, u, es⟩, w, [], i, rfl, inv, rfl, active, anch, regs, fun _ _ => rfl,
    fun pre x post eq => by simp at eq, fun pre x post j eq => by simp at eq⟩

/-- A step of a gate instruction is an anchor step only through an anchor span. -/
theorem anchored_gate {r : Row} {h : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs}
    {es : List Event} (inv : Invariant installed h s w) (active : Control.selected s)
    (reached : ReleasePC.reached s.RIP.toNat = true) (step : Engine.step P s (.run i) = .next u es)
    (anch : r.Anchored h ⟨s, .run i, u, es⟩) :
    ∃ p ∈ r.anchors, onSpan h (ThreadContext.capture s) p := by
  rcases anch with ⟨_, a⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, liveC, _⟩
  · exact a
  · have notR := (LiveCryptoDF.liveCrypto_step_core inv liveC active step).2.2.2.2.1
    rw [reached] at notR
    cases notR

/-! ## Measured rows -/

theorem row_mem {pc : BitVec 64} {kind : StepKind} (mem : (pc, kind) ∈ All.allEntries) :
    (pc.toNat, flowOf pc.toNat kind) ∈ successors := by
  rw [measured]
  exact List.mem_map_of_mem (f := fun p : BitVec 64 × StepKind => (p.1.toNat, flowOf p.1.toNat p.2))
    mem

/-- The functions of the measured text that have a RET. -/
def retFns : List Nat := [
  0x406820, 0x4067f0, 0x406720, 0x4066d0, 0x4065d0, 0x406580, 0x406520, 0x406410, 0x4063b0,
  0x406310, 0x4062b0, 0x406060, 0x406010, 0x405e70, 0x4011a0, 0x400980, 0x4005f0, 0x400560,
  0x400510, 0x400400, 0x4003d0, 0x4003b0, 0x400390, 0x400370, 0x400350, 0x400330, 0x400310,
  0x4002e0, 0x4002c0, 0x4002a0, 0x400280, 0x400260, 0x400240, 0x400220, 0x400200, 0x4001e0,
  0x4001c0, 0x4001a0, 0x400180, 0x400160, 0x400140, 0x400120, 0x400100, 0x4000e0, 0x4000c0,
  0x400047, 0x400014]

/-- Every RET lies in a function of `retFns`, and every CALL to such a function returns to a
measured PC. -/
theorem rets_checked : successors.all (fun row =>
    match row.2 with
    | .ret => retFns.contains (fnOf row.1)
    | .call t c => !(retFns.contains t) || ReleasePC.reached c
    | _ => true) = true := by decide +kernel

theorem ret_fn {pc : Nat} (mem : (pc, Flow.ret) ∈ successors) : retFns.contains (fnOf pc) = true := by
  simpa using List.all_eq_true.mp rets_checked _ mem

theorem call_cont_reached {pc t c : Nat} (mem : (pc, Flow.call t c) ∈ successors)
    (fn : retFns.contains t = true) : ReleasePC.reached c = true := by
  have one := List.all_eq_true.mp rets_checked _ mem
  simp only [fn, Bool.not_true, Bool.false_or] at one
  exact one

theorem mem_retsOf {pc : Nat} (mem : (pc, Flow.ret) ∈ successors) : pc ∈ retsOf (fnOf pc) := by
  unfold retsOf
  exact List.mem_filterMap.mpr ⟨(pc, .ret), mem, by simp⟩

/-- A row that neither calls nor returns moves along its `.next` flow. -/
theorem next_step {h : List Edge} {s u : KernelState} {se : StackEffect} {np : NextPC}
    (ss : StackAndSwitch h s) (active : Control.selected s) (next : np.Holds s u)
    (ok : nextFn s.RIP.toNat np = true) :
    ∃ ts, flowOf s.RIP.toNat (.ord se np) = .next ts ∧ u.RIP.toNat ∈ ts := by
  cases np with
  | fall n => exact ⟨_, rfl, by rw [next.1]; simp⟩
  | branch tg fo =>
    obtain ⟨_, _, _, _, dest⟩ := next
    refine ⟨_, rfl, ?_⟩
    rcases dest with d | ⟨f, same, d, _⟩
    · rw [d]; simp
    · subst same; rw [d]; simp
  | rep fl =>
    refine ⟨_, rfl, ?_⟩
    rcases next.2.2.2 with d | d
    · rw [d]; simp
    · rw [d]; simp
  | switch j =>
    obtain ⟨hripJ, hbound⟩ := next
    have hlt : (j.index s).toNat < j.count := ss.switch.bound active j hripJ
    refine ⟨_, rfl, ?_⟩
    rw [(hbound hlt).1]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr hlt, rfl⟩
  | callDirect _ | callIndirect _ | ret => cases ok

/-- An object that `boundOK` accepts misses the row's bytes. -/
theorem boundOK_apart {r : Row} {obj : ObjectBound} {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (ok : boundOK r obj = true) {a0 : Nat} (start : obj.start.At h a0) {a : Nat} (q : r.Q a) :
    a < a0 ∨ a0 + obj.capacity ≤ a := by
  obtain ⟨b, denotes, addr⟩ := start
  unfold boundOK at ok
  revert ok denotes addr
  cases obj.start.base with
  | constant c =>
    cases obj.start.offset with
    | ofNat o =>
      intro ok denotes addr
      change b = c at denotes
      subst denotes
      have := missesAll_sound ok q
      simp only [Int.ofNat_eq_natCast] at addr
      omega
    | negSucc _ => intro ok; cases ok
  | phase =>
    cases obj.start.offset with
    | ofNat o =>
      intro ok denotes addr
      change b = Control.phaseSP at denotes
      subst denotes
      have := missesAll_sound ok q
      simp only [Int.ofNat_eq_natCast] at addr
      omega
    | negSucc _ => intro ok; cases ok
  | argument depth callPC reg =>
    cases obj.start.offset with
    | ofNat o =>
      intro ok denotes addr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨rfl, ok⟩ := ok
      obtain ⟨f, found, pc, val⟩ := denotes
      split at ok
      · rename_i lo hi range
        have member : f ∈ callStack h := List.mem_of_getElem? found
        have bounds := Sub.Pid1Stack.frame_source inv (fun split => (past split).frames.2.1) member
        rw [pc] at bounds
        simp only [Sub.Pid1Stack.rspIn, range, Option.getD_some] at bounds
        have sp : (stackPtr f.edge.before).toNat = b := val.symm
        have := missesAll_sound ok q
        simp only [Int.ofNat_eq_natCast] at addr
        omega
      · cases ok
    | negSucc _ => intro ok; cases ok

/-- A RET pops the top frame and lands on its continuation. -/
theorem ret_target {h : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs}
    {es : List Event} (_inv : Invariant installed h s w) (parts : Parts h s)
    (active : Control.selected s) {np : NextPC}
    (mem : (s.RIP, StepKind.ord .retPop np) ∈ All.allEntries)
    (holds : StackEffect.retPop.Holds s u i es) (next : np.Holds s u) :
    np = .ret ∧ ∃ f tail, callStack h = f :: tail ∧
      callStack (h ++ [⟨s, .run i, u, es⟩]) = tail ∧ u.RIP = f.continuation := by
  have okT := List.all_eq_true.mp Sub.Pid1Stack.allEntries_topOk _ mem
  simp only [Sub.Pid1Stack.entryTopOk, Sub.Pid1Stack.rowTopOk, Bool.and_eq_true,
    beq_iff_eq] at okT
  obtain ⟨rfl, rt⟩ := okT
  refine ⟨rfl, ?_⟩
  have at_ : Sub.Pid1Stack.TopAt (Sub.Pid1Stack.topSpec s.RIP.toNat) (callStack h)
      (stackPtr s).toNat := parts.frames.2.2.1.visible _ (Control.activeContext active.1 active.2)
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
    have topEq : stackTop s = f.continuation := (parts.liveFrames f member).stackTop_eq active hrsp
    refine ⟨f, tail, hcs, ?_, next.2.trans topEq⟩
    rw [callStack_snoc, holds.2, hcs]
    rfl

/-! ## Registers across PID 1's own gate instruction -/

theorem own_regs {r : Row} {pc : Nat} (ok : regsOK r pc = true) {h : List Edge} {s u : KernelState}
    {w : Cursor} {i : StepInputs} {es : List Event} (inv : Invariant installed h s w)
    (active : Control.selected s) (at_ : s.RIP.toNat = pc)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ reg ∈ r.regs, u.regValue reg = s.regValue reg := by
  intro reg mem
  unfold regsOK at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with empty | ok
  · rw [List.isEmpty_iff] at empty
    rw [empty] at mem
    cases mem
  · split at ok
    · rename_i l found
      have notIn : !(l.contains reg) = true := List.all_eq_true.mp ok reg mem
      exact regSpec_of_regsAt found inv active at_ step reg (by simpa using notIn)
    · cases ok

/-! ## Bytes across PID 1's own gate instruction -/

theorem add_toNat_of_lt {x : BitVec 64} {j : Nat} (lt : x.toNat + j < 2 ^ 64) :
    (x + BitVec.ofNat 64 j).toNat = x.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt lt]

/-- PID 1's own gate instruction keeps the row's bytes when `writeOK` accepts its store. -/
theorem own_bytes_of_ok {r : Row} {h : List Edge} {s u : KernelState} {w : Cursor}
    {i : StepInputs} {es : List Event} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (active : Control.selected s) (reached : ReleasePC.reached s.RIP.toNat = true)
    (writes : ∀ wk, (s.RIP, wk) ∈ WriteCensus.All.allEntries → writeOK r s.RIP.toNat wk = true)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, r.Q a → Control.gateByte u a = Control.gateByte s a := by
  intro a q
  obtain ⟨wk, row, spec⟩ := WriteCensus.All.writeSpec_of_reached (pc := s.RIP) reached
  have ok := writes wk row
  have rspOk := (parts.frames.2.1.visible _ (Control.activeContext active.1 active.2)).1
  have frame := (spec inv active rfl step).1 a
  -- The pointer stores, by the provenance table.
  have viaTable : tableOK r s.RIP.toNat = true →
      Control.gateByte u a = Control.gateByte s a := by
    intro ok
    unfold tableOK at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨listed, ok⟩ := ok
    split at ok
    · rename_i site found
      have facts : HoldsAt gateTable h s (ThreadContext.capture s) :=
        parts.table.1 active (by simp [gateTable, ThreadContext.capture, reached])
      obtain ⟨alt, altMem, a0, start, _, keep⟩ := pointerStore_frame_of_table inv active
        (by simpa using listed) found facts step
      have objOk : boundOK r alt.object = true := List.all_eq_true.mp ok alt altMem
      exact keep a (boundOK_apart inv past objOk start q)
    · cases ok
  -- The stores bounded by every case of the table (fixed stores, session block).
  have viaCases : casesOK r s.RIP.toNat wk = true → Control.gateByte u a = Control.gateByte s a := by
    intro ok
    have facts : HoldsAt gateTable h s (ThreadContext.capture s) :=
      parts.table.1 active (by simp [gateTable, ThreadContext.capture, reached])
    obtain ⟨c, cmem, holds⟩ := cases_of_table facts
    obtain ⟨p, pmem, pok⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok c cmem)
    rw [Bool.and_eq_true, decide_eq_true_eq] at pok
    obtain ⟨a0, start, _, inside⟩ := holds.2.1 p pmem
    apply frame
    intro write
    have captured : p.1.MayWrite ((ThreadContext.capture s).install s) a := by
      rw [pok.1]
      cases k : wk <;> simpa [k, WriteCensus.WriteKind.MayWrite] using write
    have within := inside a captured
    have apart := boundOK_apart inv past pok.2 start q
    omega
  cases wk with
  | none => exact frame (fun may => may)
  | const base wd =>
    apply frame
    simp only [writeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    rintro ⟨j, hj, rfl⟩
    apply missesAll_sound ok.2 q
    rw [add_toNat_of_lt (by omega)]
    omega
  | push =>
    apply frame
    simp only [writeOK] at ok
    split at ok
    · rename_i lo hi range
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨rlo, rhi⟩ := rspOk lo hi range
      change lo ≤ (s.regValue .rsp).toNat at rlo
      change (s.regValue .rsp).toNat ≤ hi at rhi
      rintro ⟨j, hj, rfl⟩
      apply missesAll_sound ok.2 q
      have sub : (s.regValue .rsp - 8).toNat = (s.regValue .rsp).toNat - 8 := by
        rw [BitVec.toNat_sub_of_le (by
          show (8 : BitVec 64).toNat ≤ (s.regValue .rsp).toNat
          simp; omega)]
        simp
      show lo - 8 ≤ (s.regValue .rsp - 8 + BitVec.ofNat 64 j).toNat ∧
        (s.regValue .rsp - 8 + BitVec.ofNat 64 j).toNat < hi
      rw [add_toNat_of_lt (by rw [sub]; have := (s.regValue .rsp).isLt; omega), sub]
      omega
    · cases ok
  | call len =>
    apply frame
    simp only [writeOK] at ok
    split at ok
    · rename_i lo hi range
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨rlo, rhi⟩ := rspOk lo hi range
      change lo ≤ (s.regValue .rsp).toNat at rlo
      change (s.regValue .rsp).toNat ≤ hi at rhi
      rintro ⟨j, hj, rfl⟩
      apply missesAll_sound ok.2 q
      have sub : (s.regValue .rsp - 8).toNat = (s.regValue .rsp).toNat - 8 := by
        rw [BitVec.toNat_sub_of_le (by
          show (8 : BitVec 64).toNat ≤ (s.regValue .rsp).toNat
          simp; omega)]
        simp
      show lo - 8 ≤ (s.regValue .rsp - 8 + BitVec.ofNat 64 j).toNat ∧
        (s.regValue .rsp - 8 + BitVec.ofNat 64 j).toNat < hi
      rw [add_toNat_of_lt (by rw [sub]; have := (s.regValue .rsp).isLt; omega), sub]
      omega
    · cases ok
  | regDisp reg disp wd =>
    by_cases r4 : reg = 4
    · subst r4
      apply frame
      simp only [writeOK, ↓reduceIte] at ok
      split at ok
      · rename_i lo hi range
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨rlo, rhi⟩ := rspOk lo hi range
        change lo ≤ (s.regValue .rsp).toNat at rlo
        change (s.regValue .rsp).toNat ≤ hi at rhi
        rintro ⟨j, hj, rfl⟩
        apply missesAll_sound ok.2 q
        show lo + disp.toNat ≤ (s.regValue .rsp + disp + BitVec.ofNat 64 j).toNat ∧
          (s.regValue .rsp + disp + BitVec.ofNat 64 j).toNat < hi + disp.toNat + wd
        have one : (s.regValue .rsp + disp).toNat = (s.regValue .rsp).toNat + disp.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        rw [add_toNat_of_lt (by rw [one]; omega), one]
        omega
      · cases ok
    · simp only [writeOK, r4, ↓reduceIte, Bool.or_eq_true] at ok
      rcases ok with (ok | ok) | ok
      · exact viaTable ok
      · exact viaCases ok
      -- The base register's value ranges, by every case of the table.
      apply frame
      rintro ⟨j, hj, rfl⟩
      have facts : HoldsAt gateTable h s (ThreadContext.capture s) :=
        parts.table.1 active (by simp [gateTable, ThreadContext.capture, reached])
      obtain ⟨c, cmem, holds⟩ := cases_of_table facts
      obtain ⟨f, fmem, fok⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok c cmem)
      rw [Bool.and_eq_true] at fok
      obtain ⟨dest, alts⟩ := fok
      obtain ⟨v, hv, rg, rgmem, cont⟩ := holds.1 f fmem
      have rok := List.all_eq_true.mp alts rg rgmem
      split at dest
      · rename_i x hx
        rw [decide_eq_true_eq] at dest
        rw [hx] at hv
        change v = ((ThreadContext.capture s).get x).toNat at hv
        unfold rangeOK at rok
        split at rok
        · rename_i k hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at rok
          obtain ⟨⟨nonneg, nowrap⟩, miss⟩ := rok
          obtain ⟨b, hb, blo, bhi⟩ := cont
          rw [hk] at hb
          change b = k at hb
          have greg : (WriteCensus.gpr64 s reg).toNat = v := by rw [hv]; subst dest; rfl
          apply missesAll_sound miss q
          have one : (WriteCensus.gpr64 s reg + disp).toNat = v + disp.toNat := by
            rw [BitVec.toNat_add, greg, Nat.mod_eq_of_lt (by omega)]
          rw [add_toNat_of_lt (by rw [one]; omega), one]
          omega
        · cases rok
      · cases dest
  | regIdx _ _ _ _ _ =>
    simp only [writeOK, Bool.or_eq_true] at ok
    exact ok.elim viaTable viaCases
  | rep _ =>
    simp only [writeOK, Bool.or_eq_true] at ok
    exact ok.elim viaTable viaCases

theorem own_bytes {r : Row} (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc) {h : List Edge} {s u : KernelState} {w : Cursor}
    {i : StepInputs} {es : List Event} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (active : Control.selected s) (reached : ReleasePC.reached s.RIP.toNat = true) {p : Span}
    (mem : p ∈ r.live) (on : onSpan h (ThreadContext.capture s) p)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, r.Q a → Control.gateByte u a = Control.gateByte s a := by
  intro a q
  obtain ⟨_, _, _, _, writes⟩ := liveOK_parts (Row.closed_live closed mem)
  have has : p.has s.RIP.toNat = true := Span.has_iff.mpr ⟨on.1, on.2.1⟩
  by_cases byHand : r.byHand.contains s.RIP.toNat = true
  · exact hand _ (by simpa using byHand) inv parts past active rfl ⟨p, mem, on⟩ step a q
  · refine own_bytes_of_ok inv parts past active reached (fun wk row => ?_) step a q
    rcases writes (s.RIP, wk) row has with bh | ok
    · exact absurd (by simpa using bh) byHand
    · exact ok

/-! ## Steps inside a crypto call -/

/-- A footprint frame keeps PID 1's byte at an address outside the footprint. -/
theorem gateByte_of_frame {ws inside s u} (frame : CryptoBridge.FootprintFrame ws inside s u)
    (ref : KernelData.UserExecution s.external pid1) {a : Nat} (lt : a < 2 ^ 64)
    (out : ¬ inside a) : Control.gateByte u a = Control.gateByte s a := by
  have mem := frame.memory ref a 1 (by omega) (fun j hj => by
    have : j = 0 := by omega
    subst this; simpa using out)
  cases hs : Control.gateByte s a with
  | some b => exact Cleanup.gateByte_of_memory (mem.trans (Control.memory_byte hs))
  | none =>
    cases hu : Control.gateByte u a with
    | none => rfl
    | some b =>
      have back := Cleanup.gateByte_of_memory (mem.symm.trans (Control.memory_byte hu))
      rw [hs] at back
      cases back

/-- A BSS byte above the entry `%rsp` and outside the output is outside the call's footprint. -/
theorem outside_footprint {w : CryptoBridge.Wrapper} {output : Nat × Nat} {sp a : Nat}
    (above : sp ≤ a) (notOut : ¬ CryptoBridge.inRange output a) (lo : 0x408000 ≤ a)
    (hi : a < 0x554728) : ¬ w.writeFootprint output sp sp a := by
  unfold CryptoBridge.Wrapper.writeFootprint CryptoBridge.Wrapper.mayWrite
  rintro (out | ⟨_, lt⟩ | arena)
  · exact notOut out
  · omega
  · cases w <;> simp [CryptoBridge.Wrapper.arena, CryptoBridge.inRange] at arena <;> omega

theorem cryptoCalls_rows :
    ReleasePC.cryptoCalls.all (fun row =>
      decide (0x400000 ≤ row.1 ∧ row.1 < 0x407000 ∧ row.1 ≠ 0x400083 ∧
        row.1 + 5 = row.2.2 ∧ CallSetup.gateCallLength row.1 = some 5 ∧
        0x4011a0 ≤ row.2.2 ∧ row.2.2 < 0x407000 ∧ ReleasePC.reached row.2.2 = true ∧
        (row.2.1 < 0x400000 ∨ 0x407000 ≤ row.2.1))) = true := by decide +kernel

/-- One step of PID 1 inside a live crypto call: the call's edge is the top live frame, the step
keeps every BSS byte at or above the callee's entry `%rsp` outside the output, and a step back
into the gate text lands on the continuation with the callee-saved registers of the CALL. -/
theorem crypto_step {h : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs}
    {es : List Event} (inv : Invariant installed h s w) (liveC : Control.LiveCrypto h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ∃ pre e suffix im ret, h = pre ++ e :: suffix ∧ CryptoCall im e ret ∧
      callStack h = ⟨e, 5⟩ :: callStack pre ∧
      (∀ a, 0x408000 ≤ a → a < 0x554728 → (e.after.regValue .rsp).toNat ≤ a →
        ¬ CryptoBridge.inRange (im.output e.after) a →
        Control.gateByte u a = Control.gateByte s a) ∧
      (0x400000 ≤ u.RIP.toNat → u.RIP.toNat < 0x407000 →
        u.RIP.toNat = ret ∧ ∀ reg ∈ calleeSaved, u.regValue reg = e.before.regValue reg) := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  obtain ⟨ord, -, -⟩ := LiveCryptoDF.liveCrypto_step_core inv liveC active step
  obtain ⟨pre, e, suffix, im, ret, hsplit, call, c, edges, notRet, r, n, path, hlive⟩ := liveC
  have hget : h[pre.length]? = some e := by rw [hsplit]; simp
  obtain ⟨prior, invPre⟩ := inv.prefix pre.length e hget
  rw [hsplit, List.take_left] at invPre
  obtain ⟨hsolo0, hready0, hevent0⟩ :=
    (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
      ProvableZdr.Gate.Proof.Census.LiveCryptoDF.cryptoCall_after_state) invPre call
  obtain ⟨_, _, _, hkeepSuffix, -⟩ :=
    (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
      ProvableZdr.Gate.Proof.Census.LiveCryptoDF.liveCrypto_suffix_state)
      c c.path c.entry hsolo0 hready0 hevent0 edges notRet
  have frame := c.entryFrame hlive ord
  obtain ⟨ref, _, _⟩ := ord
  have row := of_decide_eq_true (List.all_eq_true.mp cryptoCalls_rows _ call.call)
  obtain ⟨loE, hiE, ne83E, _, len5E, _⟩ := row
  dsimp only at loE hiE ne83E len5E
  have hscE : stackChange e = .push ⟨e, 5⟩ := by
    obtain ⟨inputsE, hdecE, ordE⟩ := call.run
    have hevE := call.events
    rcases e with ⟨eb, ed, ea, ees⟩
    dsimp only at hdecE hevE ordE loE hiE ne83E len5E
    subst hdecE hevE
    have selE : Control.selected eb := by
      obtain ⟨refE, _, _⟩ := ordE
      exact ⟨refE.selected, by rw [TaskAt.lookup refE.toTaskAt]; exact refE.user⟩
    unfold CallSetup.stackChange
    simp [selE, ordE, ne83E, len5E]
  have hcsH : callStack h = ⟨e, 5⟩ :: callStack pre := by
    have h1 : h = (pre ++ [e]) ++ suffix := by simpa [List.append_assoc] using hsplit
    rw [h1, (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep) _ suffix hkeepSuffix,
      CallSetup.callStack_snoc, hscE]
    rfl
  refine ⟨pre, e, suffix, im, ret, hsplit, call, hcsH, fun a lo hi above notOut => ?_,
    fun lo hi => ?_⟩
  · exact gateByte_of_frame frame ref (by omega) (outside_footprint above notOut lo hi)
  · exact crypto_regs_of inv hsplit call c path hlive active.1 step lo hi

/-! ## Edges on which PID 1 does not run -/

/-- `CallsOK` with `CallMissesP`. -/
def CallsOKP (r : Row) : Prop := r.bytes = [] ∨ ∀ p ∈ r.live, CallMissesP r p

/-- `nonOwn_bytes` with `CallsOKP`. -/
theorem nonOwn_bytesP {r : Row} (closed : r.closed = true)
    (calls : CallsOKP r) {h : List Edge} {s u : KernelState} {w : Cursor}
    {d : Decision} {es : List Event} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬Control.selected s)
    (guard : ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
      ∃ p ∈ r.live, onSpan h (Pid1Prov.savedIssueContext entry) p) :
    ∀ a, r.Q a → Control.gateByte u a = Control.gateByte s a := by
  intro a q
  rcases calls with nb | calls
  · obtain ⟨b, bm, _⟩ := q
    simp [nb] at bm
  have pk := parts.prefixData
  have disjReply : ∀ answers (call : KernelData.PendingSyscall s.external pid1),
      d = .reply answers → s.external.current = some pid1 →
      s.external.pendingSyscall? pid1 = some call →
      AvoidRel.SyscallWriteDisjoint r.Q s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) := by
    intro _ call _ _ _
    obtain ⟨p, mem, on⟩ := guard call.task call.entry (TaskAt.lookup call.toTaskAt)
      (.inl (pending_phase call))
    exact (calls p mem).pending inv parts past call on
  have disjResume : ∀ answers task entry wait, d = .resume pid1 answers →
      s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      PrefixResume.WaitWriteDisjoint r.Q pid1 wait := by
    intro _ task entry wait _ found phase
    obtain ⟨p, mem, on⟩ := guard task entry found (.inr (.inl ⟨wait, phase⟩))
    exact (calls p mem).blocked inv parts past task entry wait found phase on
  have bss := Row.closed_bytes closed q
  exact (avoidRel_nonPid1Run pk parts.noKvm parts.machine notOwn disjReply disjResume step).1.bytes
    pk a ⟨bss.1, by omega⟩ q

/-- The guard of `nonOwn_bytes` for a shown context: PID 1 carries no call. -/
theorem guard_of_shown {r : Row} {h : List Edge} {s : KernelState} {ctx : ThreadContext}
    (shown : Control.scrubContext s = some ctx) :
    ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
      ∃ p ∈ r.live, onSpan h (Pid1Prov.savedIssueContext entry) p :=
  fun _ _ found carries => (not_carries_of_shown shown found carries).elim

/-- The guard of `nonOwn_bytes` for a carried call issued at a live position. -/
theorem guard_of_carried {r : Row} {h : List Edge} {s : KernelState} {task0 : Task}
    {entry0 : SyscallEntry} (found0 : s.external.task? pid1 = some task0)
    (carries0 : Coverage.Carries task0.phase entry0) {p : Span} (mem : p ∈ r.live)
    (on : onSpan h (Pid1Prov.savedIssueContext entry0) p) :
    ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
      ∃ p ∈ r.live, onSpan h (Pid1Prov.savedIssueContext entry) p := by
  intro task entry found carries
  cases Option.some.inj (found0.symm.trans found)
  rw [carries_inj carries carries0]
  exact ⟨p, mem, on⟩

/-- Exported: an edge on which PID 1 does not run keeps the bytes `Q` of PID 1's
BSS, when PID 1's carried call, if any, was issued at a position of a span whose call misses
`Q`. -/
theorem peer_step_bytes {Q : Nat → Prop} (bss : ∀ a, Q a → 0x408000 ≤ a ∧ a < 0x554728)
    {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event}
    (_inv : Invariant installed h s w) (parts : Parts h s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬Control.selected s)
    (reply : ∀ call : KernelData.PendingSyscall s.external pid1,
      AvoidRel.SyscallWriteDisjoint Q s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context))
    (resume : ∀ task entry wait, s.external.task? pid1 = some task →
      task.phase = .blocked entry wait → PrefixResume.WaitWriteDisjoint Q pid1 wait) :
    ∀ a, Q a → Control.gateByte u a = Control.gateByte s a := by
  intro a q
  have pk := parts.prefixData
  have b := bss a q
  exact (avoidRel_nonPid1Run pk parts.noKvm parts.machine notOwn
    (fun _ call _ _ _ => reply call) (fun _ task entry wait _ found phase => resume task entry wait found phase)
    step).1.bytes pk a ⟨b.1, by omega⟩ q

end Sub.Kept
end ProvableZdr.Gate.Proof
