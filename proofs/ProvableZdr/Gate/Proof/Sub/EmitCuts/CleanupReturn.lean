/- C2: machine cuts and refinement after an emitting cleanup call. -/
import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
import ProvableZdr.Gate.Proof.Sub.EmitCuts.C1Assembly

/-! # Machine cuts and refinement after an emitting cleanup call (C2)

The shape of `BootReturn`, for the five call numbers of an emitting cleanup turn (`close`,
`wait4`, `kill`, `clock_nanosleep`, `open`; `pause` is a release turn). PID 1's positions after
the edge come from `Coverage.CtxFrame` and the measured rows (`callAfter`, the return-set
generalisation of `BootReturn.socketAfter`): every live or parked context is at one of the
wrappers' `ret`s (`cleanupRets`), which retires `C2.CleanupReturnPc`. The fields that depend on
the call's effect (send-pending size, attempts, storage, child lifetime, no call held after a
`kill`) enter per edge (`CleanupInputs`). This module does not import `Machine/Invariant.lean`. -/

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup
open BootReturn (RetFacts)

/-! ## Positions after a measured call -/

/-- PID 1 after a transition that completes or continues its call `c`, whose measured returns
are `rets`. -/
structure CallAfter (rets : List Nat) (e : Edge) (c : Call) : Prop where
  current : e.after.external.current = some pid1 → Control.selected e.after
  ctx : ∀ ctx, Control.scrubContext e.after = some ctx → ctx.RIP.toNat ∈ rets
  saved : ∀ t entry, e.after.external.task? pid1 = some t →
    (t.phase = .syscall entry ∨ ∃ wait, t.phase = .blocked entry wait) →
    (Engine.syscallNumber entry.context).toNat = c.nr

theorem CallAfter.live {rets e c} (after : CallAfter rets e c) (sel : Control.selected e.after) :
    e.after.RIP.toNat ∈ rets :=
  after.ctx _ (Control.activeContext sel.1 sel.2)

/-- `BootReturn.socketAfter` for any call whose measured entries return into `rets`. -/
theorem callAfter {rets : List Nat} {h s w d u es c}
    (ret : ∀ {entry}, Coverage.MeasuredEntry entry →
      (Engine.syscallNumber entry.context).toNat = c.nr → entry.returnPoint.rip.toNat ∈ rets)
    (kpc : CurrentKernelPc s)
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) : CallAfter rets ⟨s, d, u, es⟩ c := by
  obtain ⟨T, E, found, phase, num⟩ := BootReturn.call_entry call pid
  have measured : Coverage.MeasuredEntry E := by
    rcases phase with ph | ⟨_, ph⟩
    · exact mi.pid1Ctx.pending found ph
    · exact mi.pid1Ctx.blocked found ph
  have retE : E.returnPoint.rip.toNat ∈ rets := ret measured num.symm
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
  have source : ∀ ctx, Coverage.Source s ctx → ctx.RIP.toNat ∈ rets := by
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
      obtain ⟨r, ran, rfl⟩ := BootReturn.resume_result step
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
            change u.RIP.toNat ∈ rets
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

/-! ## The cleanup returns -/

abbrev cleanupNumbers : List Nat := [3, 61, 62, 230, 2]
abbrev cleanupRets : List Nat :=
  [0x400234, 0x400272, 0x400297, 0x40034b, 0x400388, 0x4003a8, 0x4003c8, 0x4003e8]

private theorem cleanup_rows :
    Coverage.syscallRows.all (fun row => !(row.2 ∈ cleanupNumbers) || (row.1 + 2) ∈ cleanupRets) = true := by
  decide +kernel

/-- A measured entry of a cleanup call returns at its wrapper's `ret`. -/
theorem measured_return {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (nr : (Engine.syscallNumber entry.context).toNat ∈ cleanupNumbers) :
    entry.returnPoint.rip.toNat ∈ cleanupRets := by
  obtain ⟨pc, ret, regs, _⟩ := measured
  have check := List.all_eq_true.mp cleanup_rows _ regs.row
  simp only [nr, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at check
  have site : pc.toNat ∈ syscallPCs.map BitVec.toNat := List.mem_map_of_mem regs.site
  have small : pc.toNat + 2 < 2 ^ 64 := by
    rw [← Coverage.syscallRows_pcs] at site
    have bound : ∀ x ∈ Coverage.syscallRows.map Prod.fst, x + 2 < 2 ^ 64 := by decide +kernel
    exact bound _ site
  rw [ret]
  change (pc + 2).toNat ∈ cleanupRets
  rw [BitVec.toNat_add]
  simpa [Nat.mod_eq_of_lt small] using check

theorem rets_apart {n : Nat} (r : n ∈ cleanupRets) : RetFacts n := by
  simp only [cleanupRets, List.mem_cons, List.not_mem_nil, or_false] at r
  rcases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      .inl ⟨by decide, by decide⟩, by decide, by decide, by decide +kernel⟩

theorem cleanupAfter {h s w d u es c} (kpc : CurrentKernelPc s)
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr ∈ cleanupNumbers) : CallAfter cleanupRets ⟨s, d, u, es⟩ c :=
  callAfter (fun measured num => measured_return measured (num ▸ nr)) kpc inv mi step call pid

/-! ## The call numbers of an emitting cleanup turn -/

private theorem rows_unique : Coverage.syscallRows.all (fun a =>
    Coverage.syscallRows.all (fun b => a.1 != b.1 || a.2 == b.2)) = true := by
  decide +kernel

private theorem row_number {pc n m : Nat} (a : (pc, n) ∈ Coverage.syscallRows)
    (b : (pc, m) ∈ Coverage.syscallRows) : n = m := by
  have := List.all_eq_true.mp (List.all_eq_true.mp rows_unique _ a) _ b
  simpa using this

/-- An issued call of an emitting cleanup turn is one of the five cleanup calls: its issue PC is
a cleanup site (`CleanupIssuedPc`), whose measured row fixes the number, and `pause` is excluded
as in `C1.c1Classify_of`. -/
theorem issued_number (issuedPc : Cleanup.C1.CleanupIssuedPc)
    (pauseWaits : Cleanup.C1.PauseWaitsAt) {h s w d u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s) (target : MachineInv u)
    (net : NetworkDecision d = false) (engine : engineTurn s d = false)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) (covered : ¬ GateCase.Covered h s d)
    (issued : Cleanup.IssuedCall h ⟨s, d, u, es⟩ c) : c.nr ∈ cleanupNumbers := by
  obtain ⟨_, _, _, _, pc, _, _, _, _, _, mem, regs⟩ :=
    issuedPc inv mi target net engine site step emit covered issued
  have row := regs.row
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with pc' | pc' | pc' | pc' | pc' | pc' <;> rw [pc'] at row
  · exfalso
    have n34 : c.nr = 34 := row_number row (by decide +kernel)
    rcases issued.packet with ⟨_, _, _, ne⟩ | ⟨_, task, entry, wt, _, found, blocked, _, _, nonpause, num, _⟩
    · exact ne n34
    · have number : Engine.syscallNumber entry.context = 34 := by
        apply BitVec.eq_of_toNat_eq
        rw [← num, n34]; rfl
      exact nonpause (pauseWaits inv task entry wt found blocked number)
  · have n : c.nr = 3 := row_number row (by decide +kernel)
    simp [cleanupNumbers, n]
  · have n : c.nr = 61 := row_number row (by decide +kernel)
    simp [cleanupNumbers, n]
  · have n : c.nr = 62 := row_number row (by decide +kernel)
    simp [cleanupNumbers, n]
  · have n : c.nr = 230 := row_number row (by decide +kernel)
    simp [cleanupNumbers, n]
  · have n : c.nr = 2 := row_number row (by decide +kernel)
    simp [cleanupNumbers, n]

/-! ## Site and wire -/

theorem enterSite_none {u : KernelState} (off : ¬ gateUser u ∨ u.RIP.toNat ∈ cleanupRets) :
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
    · simp only [cleanupRets, List.mem_cons, List.not_mem_nil, or_false] at ret
      rcases ret with r | r | r | r | r | r | r | r <;> simp [r, ReleasePC.failHeaders]

theorem siteAt_snoc {h s d u es site} (old : siteAt h s = site) (none : enterSite u = none) :
    siteAt (h ++ [⟨s, d, u, es⟩]) u = site := by
  simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil,
    none, Option.getD_none] at old ⊢
  exact old

theorem wire_of_cleanup {h : List Edge} {u : KernelState} (w : Cursor) (site : siteAt h u = .cleanup)
    (ret : gateUser u → u.RIP.toNat ∈ cleanupRets) : WireRefinement installed h u w := by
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

/-! ## Cuts and kill cut -/

theorem not_pause {c : Call} (nr : c.nr ∈ cleanupNumbers) : c.nr ≠ 34 := by
  simp only [cleanupNumbers, List.mem_cons, List.not_mem_nil, or_false] at nr
  omega

theorem cuts_of_after {h s w d u es c} (after : CallAfter cleanupRets ⟨s, d, u, es⟩ c)
    (nr : c.nr ∈ cleanupNumbers) (pending : SendPendingCut installed (h ++ [⟨s, d, u, es⟩]))
    (low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none) :
    MachineCuts installed (h ++ [⟨s, d, u, es⟩]) u w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, pending, low⟩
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
      exact (not_pause nr same.symm).elim
  · intro sel pc
    exact ((rets_apart (after.live sel)).createOpen (by rw [pc]; rfl)).elim

/-- After a cleanup `kill` returns PID 1 holds no call (the `kill` handler does not block). -/
def KillReturned (e : Edge) (c : Call) : Prop :=
  c.nr = 62 → ∀ t entry, e.after.external.task? pid1 = some t →
    (t.phase = .syscall entry ∨ ∃ wait, t.phase = .blocked entry wait) → False

theorem kill_of_after {h s d u es c} (after : CallAfter cleanupRets ⟨s, d, u, es⟩ c)
    (done : KillReturned ⟨s, d, u, es⟩ c) : KillCut installed h u := by
  constructor
  · intro user pc
    exact ((rets_apart (after.live user)).killCalls pc).elim
  · intro user pc
    exact ((rets_apart (after.live user)).killSyscall pc).elim
  · intro t entry ft ph n62
    have same := after.saved t entry ft ph
    rw [n62] at same
    exact (done same.symm t entry ft ph).elim

/-! ## Machine control -/

theorem source_unpaused {h s w d u es c} (pmi : ∀ e ∈ h, MachineInv e.before)
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr ∈ cleanupNumbers) :
    ∀ z ∈ h, ¬ Control.AtPause z.before := by
  intro z mem pause
  have absorbed := pause_absorbed pmi inv ⟨z, mem, pause⟩
  obtain ⟨T, E, found, phase, num⟩ := BootReturn.call_entry call pid
  have measured : Coverage.MeasuredEntry E := by
    rcases phase with ph | ⟨_, ph⟩
    · exact mi.pid1Ctx.pending found ph
    · exact mi.pid1Ctx.blocked found ph
  have retE : E.returnPoint.rip.toNat ∈ cleanupRets := measured_return measured (num ▸ nr)
  have carries : Coverage.Carries T.phase E := by
    rcases phase with ph | ⟨wait, ph⟩
    · exact .inl ph
    · exact .inr (.inl ⟨wait, ph⟩)
  rw [absorbed.entry T E found carries] at retE
  exact absurd retE (by decide)

section RetInstruction
open LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open BootReturn (writes_not_mem)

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

/-- `Control.GateInstruction` at the `ret` of each cleanup wrapper (`RetGuard` rows). -/
theorem cleanup_ret_instruction {s : KernelState} {tsc pfp}
    (pc : s.RIP.toNat ∈ cleanupRets)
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
  simp only [cleanupRets, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h | h | h | h | h | h | h | h
  · have atPC : s.RIP = 0x400234 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400220.fn, Img.place_f_400220, 7, Img.Fn.f_400220.b2, Img.Fn.f_400220.code, 0x400234
  · have atPC : s.RIP = 0x400272 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400260.fn, Img.place_f_400260, 6, Img.Fn.f_400260.b2, Img.Fn.f_400260.code, 0x400272
  · have atPC : s.RIP = 0x400297 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400280.fn, Img.place_f_400280, 7, Img.Fn.f_400280.b2, Img.Fn.f_400280.code, 0x400297
  · have atPC : s.RIP = 0x40034b := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400330.fn, Img.place_f_400330, 8, Img.Fn.f_400330.b2, Img.Fn.f_400330.code, 0x40034b
  · have atPC : s.RIP = 0x400388 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400370.fn, Img.place_f_400370, 5, Img.Fn.f_400370.b2, Img.Fn.f_400370.code, 0x400388
  · have atPC : s.RIP = 0x4003a8 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400390.fn, Img.place_f_400390, 5, Img.Fn.f_400390.b2, Img.Fn.f_400390.code, 0x4003a8
  · have atPC : s.RIP = 0x4003c8 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_4003b0.fn, Img.place_f_4003b0, 5, Img.Fn.f_4003b0.b2, Img.Fn.f_4003b0.code, 0x4003c8
  · have atPC : s.RIP = 0x4003e8 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_4003d0.fn, Img.place_f_4003d0, 5, Img.Fn.f_4003d0.b2, Img.Fn.f_4003d0.code, 0x4003e8

end RetInstruction

theorem machine_of_return {rets h s d u es c} (after : CallAfter rets ⟨s, d, u, es⟩ c)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr ≠ 34)
    (facts : ∀ n ∈ rets, RetFacts n)
    (old : Control.ScrubProgress h s) (unpaused : ∀ z ∈ h, ¬ Control.AtPause z.before)
    (setup : Control.selected u → VM.SyscallSetup u ∧ Control.GateInstruction u)
    (images : Control.ImageLayout (h ++ [⟨s, d, u, es⟩]) u)
    (backing : Control.PrivateBacking u)
    (priv : Control.PrivateWrites u.external) :
    Control.MachineControl (h ++ [⟨s, d, u, es⟩]) u := by
  have context : Control.scrubContext s = none := BootReturn.source_context call pid
  have scrub : Control.ScrubProgress (h ++ [⟨s, d, u, es⟩]) u := by
    constructor
    · intro ctx live site
      exact ((facts _ (after.ctx ctx live)).stos site).elim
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
      · exact ((facts _ (after.ctx ctx live)).pauseLoop cut).elim
      · rcases List.mem_append.mp member with past | last
        · exact (unpaused z past pause).elim
        · obtain rfl := List.mem_singleton.mp last
          obtain ⟨ctx, live, _⟩ := pause
          change Control.scrubContext s = some ctx at live
          rw [context] at live; cases live
    · rintro (⟨ctx, live, rep | loop⟩ | ⟨t, ent, lookup, phase, n34⟩)
      · exact ((facts _ (after.ctx ctx live)).wipe (by rw [rep]; rfl)).elim
      · exact ((facts _ (after.ctx ctx live)).pauseLoop loop).elim
      · have saved := after.saved t ent lookup (by
          rcases phase with ph | ph
          · exact .inl ph
          · exact .inr ⟨_, ph⟩)
        rw [n34] at saved
        exact (nr saved.symm).elim
  have dispatcher : Control.DispatcherFrame u :=
    Pid1OpenSites.Launch.dispatcher_low (fun ctx live => (facts _ (after.ctx ctx live)).dispatcher)
  exact Successor.machine_of_layout images scrub dispatcher priv backing (fun active => (setup active).1)
    (fun active => .inl (setup active).2)

theorem machine_of_after {h s d u es c} (after : CallAfter cleanupRets ⟨s, d, u, es⟩ c)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr ∈ cleanupNumbers)
    (old : Control.ScrubProgress h s) (unpaused : ∀ z ∈ h, ¬ Control.AtPause z.before)
    (mi' : MachineInv u)
    (setup : Control.selected u → VM.SyscallSetup u ∧ ReadyToStepAt 0 true u)
    (images : Control.ImageLayout (h ++ [⟨s, d, u, es⟩]) u)
    (backing : Control.PrivateBacking u)
    (priv : Control.PrivateWrites u.external) :
    Control.MachineControl (h ++ [⟨s, d, u, es⟩]) u := by
  refine machine_of_return after call pid (not_pause nr) (fun _ => rets_apart) old unpaused ?_ images backing priv
  intro active
  obtain ⟨sys,cpu⟩ := setup active
  have atRet := after.live active
  have far := rets_apart atRet
  obtain ⟨read,low⟩ := Receive.ret_stack_ready mi' active far.lo far.hi far.opcode
  exact ⟨sys,cleanup_ret_instruction atRet cpu read low⟩

/-! ## Assembly -/

/-- The per-edge inputs of `cleanupArrival`. The source kernel PC identifies the
saved cleanup call. The handler supplies its effects on the target. -/
structure CleanupInputs (h : List Edge) (s : KernelState) (d : Decision) (u : KernelState)
    (es : List Event) (c : Call) : Prop where
  prefixMachine : ∀ e ∈ h, MachineInv e.before
  kernelPc : CurrentKernelPc s
  low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none
  machine : MachineInv u
  setup : Control.selected u → VM.SyscallSetup u ∧ ReadyToStepAt 0 true u
  pending : SendPendingCut installed (h ++ [⟨s, d, u, es⟩])
  attempts : AttemptRefinement installed (history (h ++ [⟨s, d, u, es⟩]))
  images : Control.ImageLayout (h ++ [⟨s, d, u, es⟩]) u
  backing : Control.PrivateBacking u
  privateWrites : Control.PrivateWrites u.external
  lifetime : ChildLifetime (h ++ [⟨s, d, u, es⟩]) u
  killReturned : KillReturned ⟨s, d, u, es⟩ c

/-- C2: the machine cuts and the refinement at the source cursor after an emitting cleanup call. -/
theorem cleanupArrival {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr ∈ cleanupNumbers)
    (input : CleanupInputs h s d u es c) :
    MachineCuts installed (h ++ [⟨s, d, u, es⟩]) u w ∧
      Refinement installed (h ++ [⟨s, d, u, es⟩]) u w := by
  have after : CallAfter cleanupRets ⟨s, d, u, es⟩ c :=
    cleanupAfter input.kernelPc inv mi step call pid nr
  have src : siteAt h s = .cleanup := gateSite_parent_of_ne_launch site (by decide)
  have site' : siteAt (h ++ [⟨s, d, u, es⟩]) u = .cleanup := by
    refine siteAt_snoc src (enterSite_none ?_)
    by_cases g : gateUser u
    · exact .inr (after.live ⟨g.1, g.2⟩)
    · exact .inl g
  have ref := inv.endpoint.refined
  refine ⟨cuts_of_after after nr input.pending input.low,
    fun _ => wire_of_cleanup w site' (fun user => after.live ⟨user.1, user.2⟩), input.attempts,
    ?_, kill_of_after after input.killReturned, input.lifetime⟩
  exact machine_of_after after call pid nr ref.machine.scrub
    (source_unpaused input.prefixMachine inv mi call pid nr) input.machine input.setup
    input.images input.backing input.privateWrites

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
