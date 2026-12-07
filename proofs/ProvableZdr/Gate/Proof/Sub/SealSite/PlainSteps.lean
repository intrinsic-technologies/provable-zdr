import ProvableZdr.Gate.Proof.Sub.SealSite.PlainHeader
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Edges
import ProvableZdr.Gate.Contracts.Attempt.Derive
import ProvableZdr.Gate.Census.All

/-! The reply plaintext: walking PID 1's code after the fork.

After the fork PID 1 calls the kernel (`kill`, `wait4`, `read`) and other tasks run between its
instructions. A walk carries a fact `Φ h s v` about the history `h`, the state `s` and PID 1's
context `v` (running, parked, or the issuing context of the call it carries) along the edges of a
"kept since" row. This file has what every such walk uses:

* `since_hist`: the induction, for a fact that speaks about the history too;
* `walk_edge`: the three kinds of edge (PID 1's own instruction; an edge while PID 1 carries no
  call; an edge while it carries one);
* `carried_edge`: what an edge does to a carried call. It stays carried, and every record the
  monitor sees of it has no result; or it has returned `val`, and the monitor sees it return
  `val`. The second half needs the explicit kernel premise `CallReturns`;
* `carried_bytes`: the bytes a carried call does not write;
* one lemma for each kind of instruction: `plain_step` (a plain instruction, by its registers),
  `call_step`, `issue_step` (a SYSCALL), `ret_step`. -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.Proof.Census ProvableZdr.Gate.Proof.WriteCensus
open ProvableZdr.Gate.Proof.Sub.Kept ProvableZdr.Gate.Proof.Launch ProvableZdr.Gate.CryptoBridge X86Proofs.Lift

/-! ### The induction -/

/-- A property of the history and the state carried along the edges after `e`. -/
theorem carried_hist {J : List Edge → KernelState → Prop} : ∀ (rest pre : List Edge) (e : Edge)
    {s : KernelState} {w : Cursor}, Invariant installed (pre ++ e :: rest) s w → J (pre ++ [e]) e.after →
    (∀ a x b, rest = a ++ x :: b → ∀ w0 w1, Invariant installed (pre ++ e :: a) x.before w0 →
      Invariant installed ((pre ++ e :: a) ++ [x]) x.after w1 → J (pre ++ e :: a) x.before →
      J ((pre ++ e :: a) ++ [x]) x.after) → J (pre ++ e :: rest) s
  | [], pre, e, s, w, inv, start, _ => by
    obtain ⟨_, rfl⟩ := reached_last (pre := pre) (e := e) inv.reached
    exact start
  | x :: rest, pre, e, s, w, inv, start, step => by
    obtain ⟨⟨w0, inv0⟩, ⟨w1, inv1⟩⟩ := inv_around inv (a := pre ++ [e]) (x := x) (b := rest) (by simp)
    have adjacent : x.before = e.after := (reached_last inv0.reached).2
    have one : J ((pre ++ [e]) ++ [x]) x.after := by
      have first := step [] x rest rfl w0 w1 (by simpa using inv0) (by simpa using inv1)
        (by rw [adjacent]; exact start)
      simpa using first
    have all := carried_hist rest (pre ++ [e]) x (s := s) (w := w) (by simpa using inv) one (by
      intro a y b cut w0' w1' i0 i1 j
      have next := step (x :: a) y b (by rw [cut]; rfl) w0' w1' (by simpa using i0) (by simpa using i1)
        (by simpa using j)
      simpa using next)
    simpa using all

/-- A property of the history and the state carried from the anchor step of a "since" fact to the
state it speaks about. -/
theorem since_hist {r : Row} (plain : r.returns = []) {J : List Edge → KernelState → Prop}
    {h : List Edge} {s : KernelState} {w : Cursor} {val : X86.Syntax.Reg → BitVec 64}
    (inv : Invariant installed h s w) (since : r.Since h s val)
    (start : ∀ {h0 : List Edge} {s0 u0 : KernelState} {i0 : StepInputs} {es0 : List Event} {w0 w1 : Cursor},
      Invariant installed h0 s0 w0 → Control.selected s0 →
      (∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture s0) p) →
      Engine.step P s0 (.run i0) = .next u0 es0 →
      Invariant installed (h0 ++ [⟨s0, .run i0, u0, es0⟩]) u0 w1 → J (h0 ++ [⟨s0, .run i0, u0, es0⟩]) u0)
    (step : ∀ {h1 : List Edge} {x : Edge} {w0 w1 : Cursor}, Invariant installed h1 x.before w0 →
      Invariant installed (h1 ++ [x]) x.after w1 →
      (∀ ctx, Here x.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan h1 ctx p) →
      J h1 x.before → J (h1 ++ [x]) x.after) : J h s := by
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, run0, sel0, anchored, _, _, stay, _⟩ := since
  have anchor := anchored_plain plain anchored
  obtain ⟨s0, d0, u0, es0⟩ := e0
  cases (show d0 = .run i0 from run0)
  have step0 : Engine.step P s0 (.run i0) = .next u0 es0 :=
    reached_edge inv.reached ⟨s0, .run i0, u0, es0⟩ (by rw [split]; simp)
  obtain ⟨_, ⟨w1, inv1⟩⟩ := inv_around inv split
  subst split
  refine carried_hist rest h0 ⟨s0, .run i0, u0, es0⟩ inv (start inv0 sel0 anchor step0 inv1) ?_
  intro a x b cut wa wb ia ib j
  exact step ia ib (fun ctx here reached => stay a x b cut ctx here reached) j

/-! ### A carried call -/

/-- Explicit kernel premise: a call PID 1 carries returns to user mode only on PID 1's own
reply or resume edge, which are the edges the monitor reads the call from. -/
def CallReturns : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState} {es : List Event}
    {task : Task} {entry : SyscallEntry} {ctx : ThreadContext}, Invariant installed h s w →
    Engine.step P s d = .next u es → s.external.task? pid1 = some task →
    Coverage.Carries task.phase entry → Control.scrubContext u = some ctx →
    ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1

/-- The call a record of PID 1 on this edge reads: the one PID 1 carries. -/
theorem call_entry {e : Edge} {c : Call} (call : e.call = some c) (parent : c.tid = pid1)
    {task : Task} {entry : SyscallEntry} (found : e.before.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) :
    c.nr = (Engine.syscallNumber entry.context).toNat ∧ c.args = Engine.syscallArguments entry.context ∧
      c.result = (Contracts.Attempt.callValue e.after pid1).map BitVec.toInt := by
  cases dec : e.decision with
  | reply a =>
    obtain ⟨ref, _, num, args, res⟩ := Contracts.Attempt.call_reply dec call
    obtain ⟨found', ph, _⟩ := Contracts.Attempt.ref_task ref
    have found'' : e.before.external.task? pid1 = some ref.task := parent ▸ found'
    cases Option.some.inj (found.symm.trans found'')
    rw [carries_inj carries (.inl ph)]
    exact ⟨num, args, parent ▸ res⟩
  | resume tid a =>
    obtain ⟨who, t, en, wait, found', ph, num, args, res⟩ := Contracts.Attempt.call_resume dec call
    have same : tid = pid1 := who.symm.trans parent
    subst same
    cases Option.some.inj (found.symm.trans found')
    rw [carries_inj carries (.inr (.inl ⟨wait, ph⟩))]
    exact ⟨num, args, res⟩
  | _ => simp [Edge.call, dec] at call

/-- The value the monitor reads when PID 1's context is visible. -/
theorem callValue_shown {u : KernelState} {ctx : ThreadContext}
    (shown : Control.scrubContext u = some ctx) :
    Contracts.Attempt.callValue u pid1 = some (ctx.get .rax) := by
  cases found : u.external.task? pid1 with
  | none => simp [Control.scrubContext, found] at shown
  | some t =>
    cases ph : t.phase with
    | user =>
      have eq : ThreadContext.capture u = ctx := by
        by_cases cur : u.external.current = some pid1
        · simpa [Control.scrubContext, found, ph, cur, guard, bind, Option.bind, pure] using shown
        · simp [Control.scrubContext, found, ph, cur, guard, bind, Option.bind] at shown
      simp [Contracts.Attempt.callValue, found, ph, bind, Option.bind, eq, pure]
    | parked held =>
      have eq : held = ctx := by
        simpa [Control.scrubContext, found, ph, bind, Option.bind, pure] using shown
      simp [Contracts.Attempt.callValue, found, ph, bind, Option.bind, eq, pure]
    | _ => simp [Control.scrubContext, found, ph, bind, Option.bind] at shown

/-- The monitor reads no value while PID 1 carries a call. -/
theorem callValue_carried {u : KernelState} {task : Task} {entry : SyscallEntry}
    (found : u.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    Contracts.Attempt.callValue u pid1 = none := by
  rcases carries with ph | ⟨wait, ph⟩ | ⟨code, ph⟩ <;>
    simp [Contracts.Attempt.callValue, found, ph, bind, Option.bind]

theorem complete_rax (entry : SyscallEntry) (v : BitVec 64) : (entry.complete v).get .rax = v := by
  simp only [SyscallEntry.complete, ThreadContext.get, ThreadContext.set]
  exact Vector.getElem_set_self _

/-- An edge while PID 1 carries the call `entry`. Afterwards PID 1 still carries it, and every
record of it on this edge has no result; or its context is the call completed with some `val`,
and the edge has a record of the call with the result `val`. -/
theorem carried_edge (returns : CallReturns) (source : ReachedSource) {h : List Edge} {s u : KernelState}
    {w : Cursor} {d : Decision} {es : List Event} {task : Task} {entry : SyscallEntry}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    ∀ v, Here u v →
      (v = Pid1Prov.savedIssueContext entry ∧
        ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.result = none) ∨
      ∃ val c, v = entry.complete val ∧ (Edge.mk s d u es).call = some c ∧ c.tid = pid1 ∧
        c.result = some val.toInt := by
  have parts := parts_of_source source inv
  have notOwn : ∀ i, d = .run i → ¬ Control.selected s :=
    fun _ _ sel => Sub.Pid1Stack.noCarries_of_selected sel found carries
  obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv parts.machine step notOwn
  rintro v (shown | ⟨task', entry', found', carries', rfl⟩)
  · right
    rcases frame.visible v shown with prev | ⟨old, entry', val, was, carries', rfl⟩
    · exact (not_carries_of_shown prev found carries).elim
    · cases Option.some.inj (found.symm.trans was)
      cases carries_inj carries carries'
      obtain ⟨c, call, parent⟩ := returns inv step found carries shown
      refine ⟨val, c, rfl, call, parent, ?_⟩
      rw [(call_entry call parent found carries).2.2, callValue_shown shown, complete_rax]
      rfl
  · left
    obtain ⟨old, was, held⟩ := frame.carries task' entry' found' carries'
    cases Option.some.inj (found.symm.trans was)
    cases carries_inj carries held
    refine ⟨rfl, fun c call parent => ?_⟩
    rw [(call_entry call parent found carries).2.2, callValue_carried found' carries']
    rfl

/-- While PID 1 carries a call, an edge keeps the bytes of its BSS that the call does not write. -/
theorem carried_bytes (source : ReachedSource) {Q : Nat → Prop}
    (bss : ∀ a, Q a → 0x408000 ≤ a ∧ a < 0x554728) {h : List Edge} {s u : KernelState} {w : Cursor}
    {d : Decision} {es : List Event} {task : Task} {entry : SyscallEntry}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (misses : AvoidRel.SyscallWriteDisjoint Q s.external (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context)) :
    ∀ a, Q a → Control.gateByte u a = Control.gateByte s a := by
  have parts := parts_of_source source inv
  have notOwn : ∀ i, d = .run i → ¬ Control.selected s :=
    fun _ _ sel => Sub.Pid1Stack.noCarries_of_selected sel found carries
  refine peer_step_bytes bss inv parts step notOwn ?_ ?_
  · intro call
    cases Option.some.inj (found.symm.trans (TaskAt.lookup call.toTaskAt))
    rw [← carries_inj carries (.inl (pending_phase call))]
    exact misses
  · intro task' entry' wait found' phase
    cases Option.some.inj (found.symm.trans found')
    have same := carries_inj carries (.inr (.inl ⟨wait, phase⟩))
    subst same
    exact Extra.KernelStop.pid1_blocked_write_disjoint parts.stop found phase misses

/-! ### The edges of a walk -/

/-- One edge of a walk, by its kind. -/
theorem walk_edge (source : ReachedSource) {Φ : List Edge → KernelState → ThreadContext → Prop}
    {h1 : List Edge} {x : Edge} {wa wb : Cursor} (ia : Invariant installed h1 x.before wa)
    (ib : Invariant installed (h1 ++ [x]) x.after wb)
    (own : ∀ i, x.decision = .run i → Control.selected x.before →
      Φ h1 x.before (ThreadContext.capture x.before) → ∀ v, Here x.after v → Φ (h1 ++ [x]) x.after v)
    (peer : ∀ v, Control.scrubContext x.before = some v → Control.scrubContext x.after = some v →
      (∀ a, 0x408000 ≤ a → a < 0x554728 → Control.gateByte x.after a = Control.gateByte x.before a) →
      (∀ c, x.call = some c → c.tid ≠ pid1) → Φ h1 x.before v → Φ (h1 ++ [x]) x.after v)
    (carried : ∀ task entry, x.before.external.task? pid1 = some task →
      Coverage.Carries task.phase entry → Φ h1 x.before (Pid1Prov.savedIssueContext entry) →
      ∀ v, Here x.after v → Φ (h1 ++ [x]) x.after v)
    (prev : ∀ v, Here x.before v → Φ h1 x.before v) : ∀ v, Here x.after v → Φ (h1 ++ [x]) x.after v := by
  have step := reached_edge ib.reached x (by simp)
  by_cases mine : ∃ i, x.decision = .run i ∧ Control.selected x.before
  · obtain ⟨i, dec, sel⟩ := mine
    exact own i dec sel (prev _ (here_capture sel))
  by_cases busy : ∃ task entry, x.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry
  · obtain ⟨task, entry, found, carries⟩ := busy
    exact carried task entry found carries (prev _ (.inr ⟨task, entry, found, carries, rfl⟩))
  have free : ∀ task entry, x.before.external.task? pid1 = some task → ¬ Coverage.Carries task.phase entry :=
    fun task entry found carries => busy ⟨task, entry, found, carries⟩
  obtain ⟨back, bytes⟩ := peer_view source ia step (fun i dec sel => mine ⟨i, dec, sel⟩) free
  intro v here
  have was := back v here
  have shownB : Control.scrubContext x.before = some v := by
    rcases was with shown | ⟨task, entry, found, carries, _⟩
    · exact shown
    · exact (free task entry found carries).elim
  have shownA : Control.scrubContext x.after = some v := by
    rcases here with shown | ⟨task, entry, found, carries, rfl⟩
    · exact shown
    · obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers ia
        (parts_of_source source ia).machine step (fun i dec sel => mine ⟨i, dec, sel⟩)
      obtain ⟨old, found', carries'⟩ := frame.carries task entry found carries
      exact (free old entry found' carries').elim
  refine peer v shownB shownA bytes (fun c call parent => ?_) (prev v was)
  obtain ⟨task, entry, found, ph, _⟩ := call_saved call parent
  rcases ph with pending | ⟨wait, blocked⟩
  · exact free task entry found (.inl pending)
  · exact free task entry found (.inr (.inl ⟨wait, blocked⟩))

/-! ### One instruction -/

/-- A row that only names registers, for the engine's `own_regs`. -/
def regRow (regs : List Syntax.Reg) : Row := { anchors := [], live := [], regs := regs }

theorem selected_of_run {s u : KernelState} (sel : Control.selected s) (row : Pid1Phase.RunRow s u) :
    Control.selected u :=
  ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩

/-- PID 1's step at an instruction that stores nothing: where it goes, and the registers it keeps
by the register table. -/
theorem plain_step {pc : BitVec 64} {se : StackEffect} {np : NextPC} (spec : StepSpec pc (.ord se np))
    (wr : WriteSpec pc .none) {regs : List Syntax.Reg} (ok : regsOK (regRow regs) pc.toNat = true)
    {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState} {es : List Event}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ np.Holds s u ∧ (∀ r ∈ regs, u.regValue r = s.regValue r) ∧
      ∀ a, Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨row, _, next⟩ := spec inv sel ip run
  exact ⟨selected_of_run sel row, next, own_regs (r := regRow regs) ok inv sel (by rw [ip]) run,
    fun a => (wr inv sel ip run).1 a (fun write => write)⟩

/-- PID 1's step at a direct CALL: it lands on the target, keeps the registers the table says,
and writes only the eight bytes below the stack pointer. -/
theorem call_step {pc target : BitVec 64} {len : Nat}
    (spec : StepSpec pc (.ord (.callPush len) (.callDirect target))) (wr : WriteSpec pc (.call len))
    {regs : List Syntax.Reg} (ok : regsOK (regRow regs) pc.toNat = true)
    {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState} {es : List Event}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) {sp : Nat} (rsp : (s.regValue .rsp).toNat = sp)
    (room : 8 ≤ sp) :
    Control.selected u ∧ u.RIP = target ∧ (∀ r ∈ regs, u.regValue r = s.regValue r) ∧
      ∀ a, a < sp - 8 ∨ sp ≤ a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨row, _, next⟩ := spec inv sel ip run
  refine ⟨selected_of_run sel row, next.1, own_regs (r := regRow regs) ok inv sel (by rw [ip]) run,
    fun a apart => (wr inv sel ip run).1 a ?_⟩
  have place : (pushAddr s).toNat = sp - 8 := by
    change (s.regValue .rsp - 8).toNat = sp - 8
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, rsp]; exact room), rsp]
    rfl
  exact store_misses (lo := sp - 8) place (by have := (s.regValue .rsp).isLt; omega) (by omega)

/-- PID 1's step at a SYSCALL: it now carries the call, whose issuing context is at the SYSCALL
with the registers of the source, `rcx` and `r11` apart. -/
theorem issue_step {pc : BitVec 64} (spec : StepSpec pc .sys) (wr : WriteSpec pc .none)
    (site : pc ∈ syscallPCs) {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs}
    {u : KernelState} {es : List Event} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = pc) (run : Engine.step P s (.run i) = .next u es) :
    ∃ entry, (Pid1Prov.savedIssueContext entry).RIP = pc ∧
      (∀ reg, reg ∉ [Syntax.Reg.rcx, .r11] → (Pid1Prov.savedIssueContext entry).get reg = s.regValue reg) ∧
      (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
      ∀ v, Here u v → v = Pid1Prov.savedIssueContext entry := by
  obtain ⟨task, entry, found, phase, _, _, _⟩ := spec inv sel ip run
  obtain ⟨rip, regs⟩ := issue_regs inv sel (ip ▸ site) run found (.inl phase)
  exact ⟨entry, rip.trans ip, regs, fun a => (wr inv sel ip run).1 a (fun write => write),
    fun v here => Here.unique here (.inr ⟨task, entry, found, .inl phase, rfl⟩)⟩

/-- The CALL site of the frame PID 1 is in, from the one span of a list that holds its PC. -/
theorem chain_of_on {l : List Span} {pc site : Nat}
    (uniq : (l.all fun p => !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi)) || p.chain == [site]) = true)
    {h : List Edge} {ctx : ThreadContext} (at_ : ctx.RIP.toNat = pc) (on : ∃ p ∈ l, onSpan h ctx p) :
    [site] <+: callSites h := by
  obtain ⟨p, mem, lo, hi, chain⟩ := on
  have one := List.all_eq_true.mp uniq p mem
  rw [at_] at lo hi
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_iff_eq] at one
  rcases one with (no | no) | same
  · exact (no lo).elim
  · exact (no hi).elim
  · exact same ▸ chain

/-- PID 1's step at a RET of a function called at `site` by a five-byte CALL: it lands after
that CALL. -/
theorem ret_step (source : ReachedSource) {pc : BitVec 64} (spec : StepSpec pc (.ord .retPop .ret))
    (wr : WriteSpec pc .none) (mem : (pc, StepKind.ord .retPop .ret) ∈ Census.All.allEntries)
    {regs : List Syntax.Reg} (ok : regsOK (regRow regs) pc.toNat = true) {site : Nat}
    (five : gateCallLength site = some 5)
    {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState} {es : List Event}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) (chain : [site] <+: callSites h) :
    Control.selected u ∧ u.RIP.toNat = site + 5 ∧ (∀ r ∈ regs, u.regValue r = s.regValue r) ∧
      ∀ a, Control.gateByte u a = Control.gateByte s a := by
  have parts := parts_of_source source inv
  obtain ⟨row, holds, next⟩ := spec inv sel ip run
  obtain ⟨_, f, tail, cs, _, urip⟩ := ret_target inv parts sel (np := .ret) (ip ▸ mem) holds next
  have member : f ∈ callStack h := cs ▸ List.mem_cons_self
  obtain ⟨_, _, _, cont⟩ := frame_fn inv member
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin member
  have top : site = Sub.Pid1Stack.callPC f := by
    unfold callSites at chain
    rw [cs, List.map_cons] at chain
    exact (List.cons_prefix_cons.mp chain).1
  have length : f.length = 5 := by
    have at_ : gateCallLength (Sub.Pid1Stack.callPC f) = some f.length := len
    rw [← top, five] at at_
    exact (Option.some.inj at_).symm
  refine ⟨selected_of_run sel row, ?_, own_regs (r := regRow regs) ok inv sel (by rw [ip]) run,
    fun a => (wr inv sel ip run).1 a (fun write => write)⟩
  rw [urip, cont, ← top, length]

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
