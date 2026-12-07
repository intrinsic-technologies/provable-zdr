/- `BootReturnState` (supplier for `Sub/Port/BootEmission.lean`). -/
import ProvableZdr.Gate.Contracts.Boot.SocketAction
import ProvableZdr.Gate.Contracts.Boot.AttestPhase
import ProvableZdr.Gate.Proof.Machine.PauseAbsorbed
import ProvableZdr.Gate.Proof.Machine.KernelPc
import ProvableZdr.Gate.Proof.Machine.Cut.LowPagesStep
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolAttempts
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.WrapperReturn

/-! # Machine cuts and refinement after a boot socket transition

`BootReturnState` (statement from `Sub/Port/BootEmission.lean`): after each of the
seven boot `SocketAction` transitions of PID 1, `MachineCuts` and `Refinement` hold at the source
cursor. This module does not import `Machine/Invariant.lean`; facts proved above it enter as
arguments of `bootReturnState_of`.

* Positions (`socketAfter`): the edge is a reply to or a resume of PID 1's call, so
  `Pid1Phase.reply`/`resume` give a `Coverage.CtxFrame`. PID 1's registers afterwards, live or
  parked, are the completion of the call's measured entry, and the measured rows put the return of
  `read`, `write`, `close`, `socket` and `connect` at their wrapper's `ret` (`socketRets`). A call
  still outstanding is the same call.
* Every PC-gated field of `MachineCuts`, `WireRefinement`, `KillCut`, the scrub progress and the
  dispatcher frame misses `socketRets`; the site stays `.boot`, so the site-gated wire fields are
  vacuous; `sendPending` and the attempts follow from the monitor at `.attest`, which the
  transition keeps (`SocketAction.observe`).
* The kernel's storage facts (`SocketStorage`) and the boot monitor phase (`BootPhase`) are named
  premises. -/

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The statement `Sub/Port/BootEmission.lean` consumes (a copy of `Boot.BootReturnState`). -/
def BootReturnState : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → gateSite h s d = .boot →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 →
    Boot.SocketAction h ⟨s, d, u, es⟩ c →
    MachineCuts installed (h ++ [⟨s, d, u, es⟩]) u w ∧ Refinement installed (h ++ [⟨s, d, u, es⟩]) u w

/-- The numbers of the boot socket calls. -/
abbrev socketNumbers : List Nat := [0, 1, 3, 41, 42]

/-- The `ret` after the `SYSCALL` of each wrapper the boot socket protocol calls: `read`
(0x4000c0), `write` (0x400160), `socket` (0x4001c0), `connect` (0x4001e0), `close` (0x400220). -/
abbrev socketRets : List Nat := [0x4000d0, 0x400170, 0x4001dc, 0x4001f5, 0x400234]

theorem SocketAction.number {h e c} (action : Boot.SocketAction h e c) : c.nr ∈ socketNumbers := by
  cases action <;> simp [*]

/-! ## Measured returns -/

private theorem socket_rows :
    Coverage.syscallRows.all (fun row => !(row.2 ∈ socketNumbers) || (row.1 + 2) ∈ socketRets) = true := by
  decide +kernel

/-- A measured entry of a socket call returns at its wrapper's `ret`. -/
theorem measured_return {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (nr : (Engine.syscallNumber entry.context).toNat ∈ socketNumbers) :
    entry.returnPoint.rip.toNat ∈ socketRets := by
  obtain ⟨pc, ret, regs, _⟩ := measured
  have check := List.all_eq_true.mp socket_rows _ regs.row
  simp only [nr, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at check
  have site : pc.toNat ∈ syscallPCs.map BitVec.toNat := List.mem_map_of_mem regs.site
  have small : pc.toNat + 2 < 2 ^ 64 := by
    rw [← Coverage.syscallRows_pcs] at site
    have bound : ∀ x ∈ Coverage.syscallRows.map Prod.fst, x + 2 < 2 ^ 64 := by decide +kernel
    exact bound _ site
  rw [ret]
  change (pc + 2).toNat ∈ socketRets
  rw [BitVec.toNat_add]
  simpa [Nat.mod_eq_of_lt small] using check

/-- What each socket return misses: the PCs the cuts, the wire fields, the kill cut, the scrub and
the dispatcher frame name. It is a gate `ret` inside the child window. -/
structure RetFacts (n : Nat) : Prop where
  serving : n ∉ [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES]
  frameWrites : n ∉ ReleasePC.frameWrites
  pause : n ≠ ReleasePC.pause
  readFrame : n ≠ ReleasePC.readFrame
  stos : n ∉ ReleasePC.stos
  pauseLoop : n ∉ ReleasePC.pauseLoop
  wipe : n ≠ 0x4000a7
  killCalls : n ∉ ReleasePC.killCalls
  killSyscall : n ≠ ReleasePC.killSyscall
  createOpen : n ≠ 0x4003b0
  dispatcher : n < 0x4011b1
  header : n ∉ [ReleasePC.headerLoop, ReleasePC.headerRead]
  body : n ∉ [ReleasePC.bodyLoop, ReleasePC.bodyRead]
  record : ¬(ReleasePC.recordScrub ≤ n ∧ n ≤ ReleasePC.recordBack)
  window : ChildWindow n
  lo : 0x400000 ≤ n
  hi : n < 0x407000
  opcode : Qemu.image.byte (0x23000 + (n - 0x400000)) = 0xc3

theorem rets_apart {n : Nat} (r : n ∈ socketRets) : RetFacts n := by
  simp only [socketRets, List.mem_cons, List.not_mem_nil, or_false] at r
  rcases r with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      .inl ⟨by decide, by decide⟩, by decide, by decide, by decide +kernel⟩

/-! ## Where PID 1 is after the transition -/

/-- Copy of the private `PauseAbsorbed.call_entry` (`Machine/PauseAbsorbed.lean`). -/
theorem call_entry {e : Edge} {c : Call} (observed : e.call = some c) (who : c.tid = pid1) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧
      (task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) ∧
      c.nr = (Engine.syscallNumber entry.context).toNat := by
  obtain ⟨s, d, u, es⟩ := e
  cases d <;> try contradiction
  case reply answers =>
    cases cur : s.external.current with
    | none => simp [Edge.call, cur] at observed
    | some tid =>
      cases found : s.external.pendingSyscall? tid with
      | none => simp [Edge.call, cur, found] at observed
      | some ref =>
        simp [Edge.call, cur, found] at observed
        subst c
        change tid = pid1 at who
        subst tid
        obtain ⟨_, task, phase⟩ := pendingSyscall_lookup ref
        exact ⟨ref.task, ref.entry, task, .inl phase, rfl⟩
  case resume tid answers =>
    cases found : s.external.task? tid with
    | none => simp [Edge.call, found] at observed
    | some t =>
      cases ph : t.phase <;> simp [Edge.call, found, ph] at observed
      subst c
      change tid = pid1 at who
      subst tid
      exact ⟨t, _, found, .inr ⟨_, ph⟩, rfl⟩

/-- Copy of the private `KernelPc.next_of_guard`. -/
theorem next_of_guard {guard : Bool} {result : Step.Result} {u events}
    (step : (if guard then .reject else result) = Step.Result.next u events) :
    result = .next u events := by
  cases guard <;> simp_all

/-- Copy of the private `KernelPc.resume_result` (`Machine/KernelPc.lean`). -/
theorem resume_result {s u es tid answers}
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ r, Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r ∧
      u = {s with external := r.kernel} := by
  cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop =>
    have result := step
    simp only [Engine.step] at result
    have body := next_of_guard (next_of_guard (next_of_guard result))
    rw [ran] at body
    cases stop <;> contradiction
  | ok r => exact ⟨r, rfl, (accepted_resume_state ran step).1⟩

/-- PID 1 after a transition that completes or continues its socket call `c`. -/
structure SocketAfter (e : Edge) (c : Call) : Prop where
  /-- As the current task PID 1 runs user code. -/
  current : e.after.external.current = some pid1 → Control.selected e.after
  /-- Its registers, live or parked, are at the `ret` of the call's wrapper. -/
  ctx : ∀ ctx, Control.scrubContext e.after = some ctx → ctx.RIP.toNat ∈ socketRets
  /-- A call it still holds is `c`. -/
  saved : ∀ t entry, e.after.external.task? pid1 = some t →
    (t.phase = .syscall entry ∨ ∃ wait, t.phase = .blocked entry wait) →
    (Engine.syscallNumber entry.context).toNat = c.nr

theorem SocketAfter.live {e c} (after : SocketAfter e c) (sel : Control.selected e.after) :
    e.after.RIP.toNat ∈ socketRets :=
  after.ctx _ (Control.activeContext sel.1 sel.2)

/-- The kernel walks behind `Pid1Phase.reply`/`resume` (`Coverage.CtxFrame`) and the measured
entry of the call. `kernelPc` is `current_kernel_pc` (`Machine/KernelPc.lean`). -/
theorem socketAfter {h s w d u es c} (kpc : CurrentKernelPc s)
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr ∈ socketNumbers) : SocketAfter ⟨s, d, u, es⟩ c := by
  obtain ⟨T, E, found, phase, num⟩ := call_entry call pid
  have measured : Coverage.MeasuredEntry E := by
    rcases phase with ph | ⟨_, ph⟩
    · exact mi.pid1Ctx.pending found ph
    · exact mi.pid1Ctx.blocked found ph
  have retE : E.returnPoint.rip.toNat ∈ socketRets := measured_return measured (num ▸ nr)
  have notSel : ¬ Control.selected s := by
    intro sel
    have user := sel.2
    rw [found] at user
    rcases phase with ph | ⟨_, ph⟩ <;> simp [ph, Task.Phase.isUser] at user
  have sameEntry : ∀ entry, Coverage.Carries T.phase entry → entry = E := by
    intro entry carries
    rcases phase with q | ⟨_, q⟩ <;> rw [q] at carries <;>
      rcases carries with p | ⟨_, p⟩ | ⟨_, p⟩ <;> (cases p <;> rfl)
  have frame : Coverage.CtxFrame s u := by
    rcases Contracts.Attempt.call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
    · change d = .reply a at dec
      subst dec
      exact Pid1Phase.reply inv mi step
    · change d = .resume c.tid a at dec
      subst dec
      exact Pid1Phase.resume inv mi step
  have source : ∀ ctx, Coverage.Source s ctx → ctx.RIP.toNat ∈ socketRets := by
    rintro ctx (⟨sel, _⟩ | ⟨task, found', ph⟩ | ⟨task, entry, v, found', carries, rfl⟩)
    · exact (notSel sel).elim
    · cases Option.some.inj (found.symm.trans found')
      rcases phase with q | ⟨_, q⟩ <;> rw [q] at ph <;> cases ph
    · cases Option.some.inj (found.symm.trans found')
      cases sameEntry entry carries
      exact retE
  have kept : ∀ t, u.external.task? pid1 = some t → Coverage.PhaseKept T.phase t.phase := by
    intro t ft
    obtain ⟨old, was, k | ⟨sel, _⟩⟩ := frame.task t ft
    · cases Option.some.inj (found.symm.trans was)
      exact k
    · exact (notSel sel).elim
  refine ⟨?_, ?_, ?_⟩
  · intro after
    rcases Contracts.Attempt.call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
    · change d = .reply a at dec
      subst dec
      exact KernelPc.reply_current inv mi step after
    · change d = .resume c.tid a at dec
      subst dec
      rw [pid] at step call
      obtain ⟨r, ran, rfl⟩ := resume_result step
      have sc : s.external.current = some pid1 := (Pid1Phase.resume_kept inv mi ran).1.selected after
      rcases kpc sc with sel | ⟨t, e, f, ph, _⟩
      · exact (notSel sel).elim
      · simp [Edge.call, f, ph] at call
  · intro ctx live
    unfold Control.scrubContext at live
    cases fu : u.external.task? pid1 with
    | none => simp [fu, bind, Option.bind] at live
    | some t =>
      simp only [fu, bind, Option.bind] at live
      cases ph : t.phase with
      | user =>
        rw [ph] at live
        cases cur : u.external.current with
        | none => simp [cur, guard, failure, Alternative.failure] at live
        | some tid =>
          by_cases same : tid = pid1
          · subst same
            simp [cur, guard, pure] at live
            subst live
            have sel : Control.selected u := ⟨cur, by rw [fu]; simp [ph, Task.Phase.isUser]⟩
            obtain ⟨ctx', held, rip, _⟩ := frame.live sel
            change u.RIP.toNat ∈ socketRets
            rw [rip]
            exact source ctx' held
          · simp [cur, same, guard, failure, Alternative.failure] at live
      | parked c' =>
        rw [ph] at live
        obtain rfl := Option.some.inj live
        have k := kept t fu
        rw [ph] at k
        rcases k with old | ⟨entry, v, carries, rfl⟩
        · rcases phase with q | ⟨_, q⟩ <;> rw [q] at old <;> cases old
        · exact source _ (.inr (.inr ⟨T, entry, v, found, carries, rfl⟩))
      | _ => rw [ph] at live; cases live
  · intro t entry ft ph
    have k := kept t ft
    rcases ph with ph | ⟨wt, ph⟩ <;> rw [ph] at k <;> simp only [Coverage.PhaseKept] at k
    · have same : entry = E := sameEntry entry (by
        rcases k with k | ⟨w, k⟩
        · exact .inl k
        · exact .inr (.inl ⟨w, k⟩))
      subst same
      exact num.symm
    · have same : entry = E := sameEntry entry (by
        rcases k with ⟨w, k⟩ | ⟨k, _⟩
        · exact .inr (.inl ⟨w, k⟩)
        · exact .inl k)
      subst same
      exact num.symm

/-- PID 1 holds its call at the source, so it has no scrub context there. -/
theorem source_context {e : Edge} {c : Call} (call : e.call = some c) (pid : c.tid = pid1) :
    Control.scrubContext e.before = none := by
  obtain ⟨T, E, found, phase, _⟩ := call_entry call pid
  rcases phase with ph | ⟨_, ph⟩ <;> simp [Control.scrubContext, found, ph, bind, Option.bind]

/-! ## Site and wire -/

/-- At a socket return, or off the processor, PID 1 enters no site. -/
theorem enterSite_none {u : KernelState} (off : ¬ gateUser u ∨ u.RIP.toNat ∈ socketRets) :
    enterSite u = none := by
  unfold enterSite
  rcases off with off | ret
  · have idle : (u.external.current != some pid1 ||
        !(u.external.task? pid1).any (fun t => t.phase.isUser)) = true := by
      unfold gateUser at off
      by_cases cur : u.external.current = some pid1
      · have : (u.external.task? pid1).any (fun t => t.phase.isUser) = false := by
          cases hx : (u.external.task? pid1).any (fun t => t.phase.isUser)
          · rfl
          · exact (off ⟨cur, hx⟩).elim
        simp [this]
      · simp [cur]
    simp [idle]
  · split
    · rfl
    · simp only [socketRets, List.mem_cons, List.not_mem_nil, or_false] at ret
      rcases ret with r | r | r | r | r <;> simp [r, ReleasePC.failHeaders]

theorem siteAt_snoc {h s d u es} (site : siteAt h s = .boot) (none : enterSite u = none) :
    siteAt (h ++ [⟨s, d, u, es⟩]) u = .boot := by
  simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil,
    none, Option.getD_none] at site ⊢
  exact site

/-- Every wire field is vacuous in the boot prefix when PID 1 is off the processor or at a socket
return (as `Cleanup.C2.wire_of_cleanup` for the cleanup returns). -/
theorem wire_of_boot {h : List Edge} {u : KernelState} (w : Cursor) (site : siteAt h u = .boot)
    (ret : gateUser u → u.RIP.toNat ∈ socketRets) : WireRefinement installed h u w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro header user mem
    have far := rets_apart (ret user)
    cases header
    · simp only [Bool.false_eq_true, ↓reduceIte] at mem
      exact (far.body mem).elim
    · simp only [↓reduceIte] at mem
      exact (far.header mem).elim
  · intro _ _ _ _ _ rf
    rw [site] at rf
    cases rf
  · intro user mem
    exact ((rets_apart (ret user)).frameWrites mem).elim
  · intro _ _ _ _ _ wr
    rw [site] at wr
    simp [Site.writes] at wr
  · intro _ rf
    rw [site] at rf
    cases rf
  · intro _ wr
    rw [site] at wr
    simp [Site.writes] at wr
  · intro _ rf
    rw [site] at rf
    cases rf
  · intro _ wr
    rw [site] at wr
    simp [Site.writes] at wr
  · intro user lo hi
    exact ((rets_apart (ret user)).record ⟨lo, hi⟩).elim
  · intro _ mem
    rw [site] at mem
    simp at mem

/-! ## Cuts, kill cut and child lifetime -/

theorem number_ne {c : Call} (nr : c.nr ∈ socketNumbers) {n : Nat}
    (bad : n ∈ [34, 57, 61, 62]) : c.nr ≠ n := by
  simp only [socketNumbers, List.mem_cons, List.not_mem_nil, or_false] at nr bad
  omega

theorem cuts_of_after {h s w d u es c} (after : SocketAfter ⟨s, d, u, es⟩ c)
    (nr : c.nr ∈ socketNumbers)
    (phase : (monAt installed (h ++ [⟨s, d, u, es⟩])).session.phase = .attest)
    (low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none) :
    MachineCuts installed (h ++ [⟨s, d, u, es⟩]) u w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, low⟩
  · rintro ⟨cur, user, pc⟩
    have far := rets_apart (after.live ⟨cur, user⟩)
    exact (far.readFrame (by rw [pc]; rfl)).elim
  · intro cur mem
    exact ((rets_apart (after.live (after.current cur))).serving mem).elim
  · intro cur mem
    exact ((rets_apart (after.live (after.current cur))).frameWrites mem).elim
  · intro cur pc
    exact ((rets_apart (after.live (after.current cur))).pause pc).elim
  · rintro (⟨ctx, live, pc⟩ | ⟨t, entry, ft, sys, n34⟩)
    · have far := rets_apart (after.ctx ctx live)
      rcases List.mem_cons.mp pc with eq | mem
      · exact (far.wipe eq).elim
      · exact (far.pauseLoop mem).elim
    · have ph : t.phase = .syscall entry := by
        revert sys
        generalize t.phase = p
        cases p <;> simp [Task.Phase.syscallEntry?]
      have same := after.saved t entry ft (.inl ph)
      rw [n34] at same
      exact (number_ne nr (n := 34) (by decide) same.symm).elim
  · intro sel pc
    exact ((rets_apart (after.live sel)).createOpen (by rw [pc]; rfl)).elim
  · intro notReceiving
    exact (notReceiving (by rw [phase]; exact .attest)).elim

theorem kill_of_after {h s d u es c} (after : SocketAfter ⟨s, d, u, es⟩ c)
    (nr : c.nr ∈ socketNumbers) : KillCut installed h u := by
  constructor
  · intro user pc
    exact ((rets_apart (after.live user)).killCalls pc).elim
  · intro user pc
    exact ((rets_apart (after.live user)).killSyscall pc).elim
  · intro t entry ft ph n62
    have same := after.saved t entry ft ph
    rw [n62] at same
    exact (number_ne nr (n := 62) (by decide) same.symm).elim

theorem lifetime_of_after {h s d u es c} (life : ChildLifetime h s)
    (after : SocketAfter ⟨s, d, u, es⟩ c) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr ∈ socketNumbers)
    (tasks : ∀ t, t ∈ u.external.tasks → t ∈ s.external.tasks)
    (groups : ∀ p, p ∈ u.external.processes → p ∈ s.external.processes) :
    ChildLifetime (h ++ [⟨s, d, u, es⟩]) u := by
  have keep : childAfter (outstandingChild h) ⟨s, d, u, es⟩ = outstandingChild h := by
    simp only [socketNumbers, List.mem_cons, List.not_mem_nil, or_false] at nr
    rcases nr with n | n | n | n | n <;> simp [childAfter, call, pid, n]
  exact life.advance (e := ⟨s, d, u, es⟩) keep tasks groups
    (fun _ _ cur user => (rets_apart (after.live ⟨cur, user⟩)).window)

/-! ## The kernel PC from the machine invariant of the prefix -/

/-! ## No pause before a boot socket call -/

/-- PID 1 holds a socket call at the source, whose return point is a socket wrapper's `ret`, not
the pause loop's `0x4000b0`. So no earlier source was at the pause (`pause_absorbed`). -/
theorem source_unpaused {h s w d u es c} (pmi : ∀ e ∈ h, MachineInv e.before)
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr ∈ socketNumbers) :
    ∀ z ∈ h, ¬ Control.AtPause z.before := by
  intro z mem pause
  have absorbed := pause_absorbed pmi inv ⟨z, mem, pause⟩
  obtain ⟨T, E, found, phase, num⟩ := call_entry call pid
  have measured : Coverage.MeasuredEntry E := by
    rcases phase with ph | ⟨_, ph⟩
    · exact mi.pid1Ctx.pending found ph
    · exact mi.pid1Ctx.blocked found ph
  have retE : E.returnPoint.rip.toNat ∈ socketRets := measured_return measured (num ▸ nr)
  have carries : Coverage.Carries T.phase E := by
    rcases phase with ph | ⟨wait, ph⟩
    · exact .inl ph
    · exact .inr (.inl ⟨wait, ph⟩)
  rw [absorbed.entry T E found carries] at retE
  exact absurd retE (by decide)

/-! ## The `ret` of each socket wrapper is a gate instruction -/

section RetInstruction
open LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- Copy of the private `writes_not_mem` of `Pid1OpenSites/Launch/WrapperReturn.lean`. -/
theorem writes_not_mem {cs : List Component} (check : cs.all (fun c => !c.isMem) = true)
    (c : Component) (mem : c ∈ cs) : c.isMem = false := by
  simpa using List.all_eq_true.mp check c mem

set_option hygiene false in
/-- Copy of the local `ret_instr` macro of `Pid1OpenSites/Launch/WrapperReturn.lean`. -/
local macro "ret_instr " fn:ident "," place:ident "," idx:num "," body:ident "," code:ident "," pc:num : tactic =>
  `(tactic|
    (refine ⟨⟨⟨⟨$fn, $place⟩, 2, $idx, $body $place⟩, by rw [atPC]; kernel_rfl, ?_⟩,
        fun _ => mid.of_inputs, ?_⟩
     · intro t view j
       obtain ⟨rip, pre⟩ := mkPre t view j
       rw [rip]
       simp [$body:ident, Control.guards, show ($place).pc $code $idx = ($pc : BitVec 64) from rfl]
       exact ⟨pre, writesOk_noMem (writes_not_mem (by kernel_rfl))⟩
     · intro repeated; rw [next.ready.repeatClear] at repeated; contradiction))

/-- `Control.GateInstruction` at the `ret` of each socket wrapper (`launch_ret_instruction` for
the read, write and connect wrappers; the close and socket wrappers use the `RetGuard` rows
`f_4001c0` block 2 index 8 and `f_4001e0` block 2 index 6). -/
theorem socket_ret_instruction {s : KernelState} {tsc pfp}
    (pc : s.RIP.toNat ∈ socketRets)
    (next : ReadyToStepAt tsc pfp s) (read : Readable s.external (stackPtr s) 8)
    (low : (stackTop s).toNat < LinuxUserProofs.Memory.userLimit) : Control.GateInstruction s := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pfp)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pfp
  have mid : ReadyMidRepAt tsc pfp s := next.midRep
  have mkPre : ∀ (t : KernelState)
      (same : Control.GuardFrame t s)
      (j : StepInputs), t.RIP = s.RIP ∧ ForAllInputs (DataRetPre s.RIP) (attemptState t j.bits) := by
    intro t same j
    have rip : t.RIP = s.RIP := same.rip
    have access : Readable t.external (stackPtr t) 8 := by
      rw [same.stackPtr]; exact (same.readable _ _).mpr read
    have word : stackTop t = stackTop s := same.stackTop
    exact ⟨rip, (forAllInputs_dataRetPre (s := attemptState t j.bits) rip).mpr
      ⟨access, by change (stackTop t).toNat < _; rw [word]; exact low⟩⟩
  have toBv (n : Nat) (hn : s.RIP.toNat = n) : s.RIP = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by
      have hlt : n < 2^64 := hn ▸ s.RIP.isLt
      rw [hn]; exact (Nat.mod_eq_of_lt hlt).symm)
  simp only [socketRets, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h | h | h | h | h
  · have atPC : s.RIP = 0x4000d0 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_4000c0.fn, Img.place_f_4000c0, 5, Img.Fn.f_4000c0.b2, Img.Fn.f_4000c0.code, 0x4000d0
  · have atPC : s.RIP = 0x400170 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400160.fn, Img.place_f_400160, 5, Img.Fn.f_400160.b2, Img.Fn.f_400160.code, 0x400170
  · have atPC : s.RIP = 0x4001dc := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_4001c0.fn, Img.place_f_4001c0, 8, Img.Fn.f_4001c0.b2, Img.Fn.f_4001c0.code, 0x4001dc
  · have atPC : s.RIP = 0x4001f5 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_4001e0.fn, Img.place_f_4001e0, 6, Img.Fn.f_4001e0.b2, Img.Fn.f_4001e0.code, 0x4001f5
  · have atPC : s.RIP = 0x400234 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400220.fn, Img.place_f_400220, 7, Img.Fn.f_400220.b2, Img.Fn.f_400220.code, 0x400234

end RetInstruction

/-! ## Machine control -/

/-- The machine control after a boot socket transition (as `wrapper_return` for the launch
wrappers). The source holds PID 1's call, so it has no scrub context, and no earlier source was
at the pause. -/
theorem machine_of_after {h s d u es c} (after : SocketAfter ⟨s, d, u, es⟩ c)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr ∈ socketNumbers)
    (old : Control.ScrubProgress h s) (unpaused : ∀ z ∈ h, ¬ Control.AtPause z.before)
    (mi' : MachineInv u)
    (setup : Control.selected u → VM.SyscallSetup u ∧ ReadyToStepAt 0 true u)
    (images : Control.ImageLayout (h ++ [⟨s, d, u, es⟩]) u)
    (backing : Control.PrivateBacking u)
    (priv : Control.PrivateWrites u.external) :
    Control.MachineControl (h ++ [⟨s, d, u, es⟩]) u := by
  have context : Control.scrubContext s = none := source_context call pid
  have scrub : Control.ScrubProgress (h ++ [⟨s, d, u, es⟩]) u := by
    constructor
    · intro ctx live site
      exact ((rets_apart (after.ctx ctx live)).stos site).elim
    · intro pre edge tail split peer ctx live site a n v progress
      rcases List.eq_nil_or_concat tail with rfl | ⟨prior, last, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp split
        change Control.scrubContext s = some ctx at live
        rw [context] at live; cases live
      · have eqn : h ++ [⟨s, d, u, es⟩] = (pre ++ edge :: prior) ++ [last] := by
          simpa only [List.concat_eq_append, List.append_assoc, List.cons_append] using split
        exact old.peer pre edge prior (List.append_singleton_inj.mp eqn).1 peer ctx live
          site a n v progress
    · rintro (⟨ctx, live, cut⟩ | ⟨z, member, pause⟩)
      · exact ((rets_apart (after.ctx ctx live)).pauseLoop cut).elim
      · rcases List.mem_append.mp member with past | last
        · exact (unpaused z past pause).elim
        · obtain rfl := List.mem_singleton.mp last
          obtain ⟨ctx, live, _⟩ := pause
          change Control.scrubContext s = some ctx at live
          rw [context] at live; cases live
    · rintro (⟨ctx, live, rep | loop⟩ | ⟨t, ent, lookup, phase, n34⟩)
      · exact ((rets_apart (after.ctx ctx live)).wipe (by rw [rep]; rfl)).elim
      · exact ((rets_apart (after.ctx ctx live)).pauseLoop loop).elim
      · have saved := after.saved t ent lookup (by
          rcases phase with ph | ph
          · exact .inl ph
          · exact .inr ⟨_, ph⟩)
        rw [n34] at saved
        exact (number_ne nr (n := 34) (by decide) saved.symm).elim
  have dispatcher : Control.DispatcherFrame u :=
    Pid1OpenSites.Launch.dispatcher_low (fun ctx live => (rets_apart (after.ctx ctx live)).dispatcher)
  exact Successor.machine_of_layout images scrub dispatcher priv backing (fun active => (setup active).1)
    (fun active => by
      obtain ⟨_, ready⟩ := setup active
      have atRet := after.live active
      have far := rets_apart atRet
      obtain ⟨read, low⟩ := Receive.ret_stack_ready mi' active far.lo far.hi far.opcode
      exact .inl (socket_ret_instruction atRet ready read low))

/-! ## Assembly -/

/-- What a boot socket transition keeps that the positions do not give: the NSM log, PID 1's
tasks and processes, and the three storage facts of the machine control. NAMED INPUT
(the boot ledger's socket reply/resume walks; handler frames from `catalogHandlerFrames`). -/
structure SocketStorage (h : List Edge) (e : Edge) : Prop where
  log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests
  tasks : ∀ t, t ∈ e.after.external.tasks → t ∈ e.before.external.tasks
  groups : ∀ p, p ∈ e.after.external.processes → p ∈ e.before.external.processes
  images : Control.ImageLayout (h ++ [e]) e.after
  backing : Control.PrivateBacking e.after
  privateWrites : Control.PrivateWrites e.after.external

/-- The per-edge inputs of `bootReturn`. `prefixMachine` is `SourceFacts.prefixMachine`; `low` is
`Cut.lowPagesClear_step replyLowAbsent resumeSource prefixMachine inv mi step`; `machine` is the
successor machine invariant; `setup` is `HandlerWalks.wrapper_setup` at the edge; `phase` is the boot
ledger's `.attest` phase; `storage` is `SocketStorage`. -/
structure BootInputs (h : List Edge) (s : KernelState) (d : Decision) (u : KernelState)
    (es : List Event) : Prop where
  prefixMachine : ∀ e ∈ h, MachineInv e.before
  low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none
  machine : MachineInv u
  setup : Control.selected u → VM.SyscallSetup u ∧ ReadyToStepAt 0 true u
  phase : (monAt installed h).session.phase = .attest
  storage : SocketStorage h ⟨s, d, u, es⟩

/-- The machine cuts and the refinement after one boot socket transition of PID 1. -/
theorem bootReturnWithPc {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : gateSite h s d = .boot) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (action : Boot.SocketAction h ⟨s, d, u, es⟩ c) (input : BootInputs h s d u es)
    (pc : CurrentKernelPc s) :
    MachineCuts installed (h ++ [⟨s, d, u, es⟩]) u w ∧
      Refinement installed (h ++ [⟨s, d, u, es⟩]) u w := by
  have nr := SocketAction.number action
  have after : SocketAfter ⟨s, d, u, es⟩ c :=
    socketAfter pc inv mi step call pid nr
  have src : siteAt h s = .boot := gateSite_parent_of_ne_launch site (by decide)
  obtain ⟨idle, liveMon⟩ := Boot.attest_phase input.phase
  have actor : (Edge.mk s d u es).actor = some pid1 := by
    rw [← pid]; exact Contracts.Reply.call_actor call
  obtain ⟨_, _, _, same, _⟩ := action.observe inv.endpoint.channels call pid actor
    input.storage.log input.phase idle liveMon
  have mon : monAt installed (h ++ [⟨s, d, u, es⟩]) =
      {monAt installed h with pos := (monAt installed h).pos + 1} := by
    have snoc : monAt installed (h ++ [⟨s, d, u, es⟩]) =
        {observe installed (monAt installed h) ⟨s, d, u, es⟩ with pos := (monAt installed h).pos + 1} := by
      simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [snoc, same]
  have phase' : (monAt installed (h ++ [⟨s, d, u, es⟩])).session.phase = .attest := by
    rw [mon]; exact input.phase
  have site' : siteAt (h ++ [⟨s, d, u, es⟩]) u = .boot := by
    refine siteAt_snoc src (enterSite_none ?_)
    by_cases g : gateUser u
    · exact .inr (after.live ⟨g.1, g.2⟩)
    · exact .inl g
  have ref := inv.endpoint.refined
  refine ⟨cuts_of_after after nr phase' input.low, fun _ => wire_of_boot w site' ?_, ?_,
    ?_, kill_of_after after nr, ?_⟩
  · exact fun user => after.live ⟨user.1, user.2⟩
  · have reading : Contracts.Wire.Receiving (monAt installed h).session.phase := by
      rw [input.phase]; exact .attest
    exact ReadParts.attempts_of_finished ref.attempts (ReadParts.finished_before inv reading)
      (.inl (by rw [mon]))
  · exact machine_of_after after call pid nr ref.machine.scrub
      (source_unpaused input.prefixMachine inv mi call pid nr) input.machine input.setup
      input.storage.images input.storage.backing input.storage.privateWrites
  · exact lifetime_of_after ref.lifetime after call pid nr input.storage.tasks input.storage.groups

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
