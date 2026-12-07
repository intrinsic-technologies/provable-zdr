import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameReadDefs
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkCalm
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SiteCaller

/-! # The read-section walk: every edge that is not a selected PID-1 instruction

`Walk.other`: the walk's invariant across an accepted edge whose decision is not a `.run` of the
selected PID 1. Three cases:

* no child is outstanding and the edge records no call: the edge is idle (`IdleFrame`) and every
  clause moves along it unchanged;
* no child is outstanding and the edge records a call: the call is PID 1's saved one; under a
  read call it is the wire read, and `ReadEdge` gives the trail, the pending facts of an entry
  that stays saved and the returned facts of the completed context (which is at the wrapper's
  `ret`, a PC without a clause of its own);
* a child is outstanding: every clause at the target leads back to a clause at the source, which
  says that no child is outstanding. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census
open Contracts.Wire

/-! ### Table facts -/

theorem mem_of_lookup {l : List (Nat × Loc)} {n : Nat} {loc : Loc}
    (look : l.lookup n = some loc) : (n, loc) ∈ l := by
  induction l with
  | nil => simp at look
  | cons x l ih =>
    obtain ⟨m, c⟩ := x
    rw [List.lookup_cons] at look
    split at look
    · rename_i eq
      cases look
      obtain rfl : n = m := by simpa using eq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih look)

theorem walkPC_of_lookup {pc : Nat} {loc : Loc} (look : locTable.lookup pc = some loc) :
    pc ∈ walkPCs :=
  List.mem_map.mpr ⟨(pc, loc), mem_of_lookup look, rfl⟩

theorem Vis.off {pc : Nat} (look : locTable.lookup pc = none) (h : List Edge) (s : KernelState)
    (ctx : Ctx) : Vis pc h s ctx := by
  unfold Vis
  rw [look]
  trivial

/-- Every fact at a visible context says that no child is outstanding. -/
theorem Vis.noChild {pc : Nat} {h : List Edge} {s : KernelState} {ctx : Ctx} {loc : Loc}
    (vis : Vis pc h s ctx) (look : locTable.lookup pc = some loc) : outstandingChild h = none := by
  unfold Vis at vis
  rw [look] at vis
  cases loc <;> first
    | exact vis.2
    | (obtain ⟨_, _, _, trail, _⟩ := vis
       exact trail.noChild)

/-! ### Completed entries -/

theorem returns_checked :
    (Coverage.syscallRows.map Prod.fst).all
      (fun n => decide (n + 2 < 2 ^ 64) && (locTable.lookup (n + 2)).isNone) = true := by
  decide

theorem toNat_add_two (pc : BitVec 64) : (BitVec.add pc 2).toNat = (pc.toNat + 2) % 2 ^ 64 := by
  change (pc + 2).toNat = _
  rw [BitVec.toNat_add]
  rfl

/-- The return point of a measured call carries no fact of the walk. -/
theorem lookup_return {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry) :
    locTable.lookup entry.returnPoint.rip.toNat = none := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst :=
    List.mem_map.mpr ⟨_, regs.row, rfl⟩
  have ok := List.all_eq_true.mp returns_checked _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
  rw [rip, toNat_add_two, Nat.mod_eq_of_lt ok.1]
  exact ok.2

theorem Vis.completed {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (v : BitVec 64) (h : List Edge) (u : KernelState) :
    Vis (entry.complete v).RIP.toNat h u (entry.complete v) :=
  Vis.off (by rw [syscallComplete_rip]; exact lookup_return measured) h u _

/-- A measured entry that returns to the read wrapper's `ret` is a `read`. -/
theorem read_of_return {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (ret : entry.returnPoint.rip = 0x4000d0) :
    (Engine.syscallNumber entry.context).toNat = 0 := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have row := regs.row
  have sum : (BitVec.add pc 2).toNat = 0x4000d0 := by
    rw [← rip, ret]
    rfl
  rw [toNat_add_two] at sum
  simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at row
  omega

theorem carries_unique {phase : Task.Phase} {a b : SyscallEntry} (x : Coverage.Carries phase a)
    (y : Coverage.Carries phase b) : a = b := by
  rcases x with x | ⟨_, x⟩ | ⟨_, x⟩ <;> rcases y with y | ⟨_, y⟩ | ⟨_, y⟩ <;>
    cases x.symm.trans y <;> rfl

/-- With no child outstanding every recorded call is PID 1's. -/
theorem call_pid1 {h s w d u es c} (inv : Invariant installed h s w)
    (noChild : outstandingChild h = none) (call : (Edge.mk s d u es).call = some c) :
    c.tid = pid1 := by
  have dom : ProcessDomain s.external none := noChild ▸ inv.endpoint.refined.lifetime.domain
  rcases Contracts.Attempt.call_cases call with ⟨a, reply, _⟩ | ⟨a, resume⟩
  · obtain ⟨ref, _, _⟩ := Contracts.Attempt.call_reply reply call
    exact dom.onlyTask _ _ (Contracts.Attempt.ref_task ref).1
  · obtain ⟨_, task, entry, wait, found, _⟩ := Contracts.Attempt.call_resume resume call
    exact dom.onlyTask _ _ found

/-! ### The step -/

/-- The walk's invariant across every edge that is not a selected PID-1 instruction. -/
theorem Walk.other_of (idle : IdleFrame) {h s w d u es}
    (inv : Invariant installed h s w) (mi : MachineInv s) (sk : Skel h s) (read : ReadEdgeAt h s d u es)
    (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s) (walk : Walk h s) :
    Walk (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  have callerOld : ∀ {pc : Nat}, Caller (h ++ [⟨s, d, u, es⟩]) pc → Caller h pc :=
    fun c => (caller_keep keep _).mp c
  -- a target that shows a context inside the read section opens no site
  have clear : ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP.toNat ∈ insidePCs →
      enterSite u = none := by
    intro ctx vis inside
    by_cases sel : Control.selected u
    · cases visible_selected sel vis
      exact enterSite_none_of_inside inside
    · exact enterSite_none_of_unselected sel
  have wrapperClear : ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP.toNat ∈ wrapperPCs →
      siteAt (h ++ [⟨s, d, u, es⟩]) u = siteAt h s := by
    intro ctx vis inW
    exact siteAt_snoc_none (e := ⟨s, d, u, es⟩)
      (clear ctx vis (by unfold insidePCs; exact List.mem_append_right _ inW))
  have savedClear : ∀ task entry, u.external.task? pid1 = some task →
      Coverage.Carries task.phase entry → siteAt (h ++ [⟨s, d, u, es⟩]) u = siteAt h s := by
    intro task entry found carries
    exact siteAt_snoc_none (e := ⟨s, d, u, es⟩) (enterSite_none_of_unselected fun sel =>
      Sub.Pid1Stack.noCarries_of_selected sel found carries)
  by_cases child : outstandingChild h = none
  · cases call : (Edge.mk s d u es).call with
    | none =>
      -- an idle edge
      have idl := idle inv mi child step notOwn call
      have calm : Calm h ⟨s, d, u, es⟩ := idl.calm call
      have sm : Same h (h ++ [⟨s, d, u, es⟩]) s u := idl.same call
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ctx vis
        have old := walk.visible ctx (idl.visible ctx vis)
        cases look : locTable.lookup ctx.RIP.toNat with
        | none => exact Vis.off look _ _ _
        | some loc =>
          refine Vis.calm (e := ⟨s, d, u, es⟩) old calm sm fun notLoad notWeights notReq notAtt =>
            clear ctx vis ?_
          unfold insidePCs
          exact List.mem_append_left _ (List.mem_filter.mpr
            ⟨walkPC_of_lookup look, by simp [notLoad, notWeights, notReq, notAtt]⟩)
      · intro ctx vis inW caller
        obtain ⟨h0, s0, w0, trail, fact⟩ :=
          walk.header ctx (idl.visible ctx vis) inW (callerOld caller)
        refine ⟨h0, s0, w0, Trail.calm (e := ⟨s, d, u, es⟩) trail calm
          ((wrapperClear ctx vis inW).trans trail.site), ?_⟩
        by_cases ret : ctx.RIP.toNat = 0x4000d0
        · rw [ite_eq_left ret] at fact ⊢
          exact fact.keep sm rfl rfl
        · rw [ite_eq_right ret] at fact ⊢
          exact fact.keep sm rfl
      · intro ctx vis inW caller
        obtain ⟨h0, s0, w0, trail, fact⟩ :=
          walk.body ctx (idl.visible ctx vis) inW (callerOld caller)
        refine ⟨h0, s0, w0, Trail.calm (e := ⟨s, d, u, es⟩) trail calm
          ((wrapperClear ctx vis inW).trans trail.site), ?_⟩
        by_cases ret : ctx.RIP.toNat = 0x4000d0
        · rw [ite_eq_left ret] at fact ⊢
          exact fact.keep sm rfl rfl rfl rfl
        · rw [ite_eq_right ret] at fact ⊢
          exact fact.keep sm rfl rfl rfl
      · intro task entry found carries
        obtain ⟨old, was, held⟩ := idl.carried task entry found carries
        have site := savedClear task entry found carries
        refine ⟨fun caller => ?_, fun caller => ?_⟩
        · obtain ⟨h0, s0, w0, trail, pend⟩ := (walk.carried old entry was held).1 (callerOld caller)
          exact ⟨h0, s0, w0, Trail.calm (e := ⟨s, d, u, es⟩) trail calm (site.trans trail.site),
            pend.keep sm rfl⟩
        · obtain ⟨h0, s0, w0, trail, pend⟩ := (walk.carried old entry was held).2 (callerOld caller)
          exact ⟨h0, s0, w0, Trail.calm (e := ⟨s, d, u, es⟩) trail calm (site.trans trail.site),
            pend.keep sm rfl rfl rfl⟩
    | some c =>
      -- PID 1's saved call
      have pid := call_pid1 inv child call
      obtain ⟨task, entry, found, carries, number⟩ := carried_of_call call pid
      dsimp only at found
      have hidden := hidden_of_carries found carries
      have measured := Sub.Pid1Stack.measured_of_carries mi found carries
      -- every context shown at the target is the completed entry
      have shown : ∀ ctx, Control.scrubContext u = some ctx → ∃ v, ctx = entry.complete v := by
        intro ctx vis
        rcases frame.visible ctx vis with old | ⟨task', entry', v, found', carries', rfl⟩
        · rw [hidden] at old
          cases old
        · obtain rfl : task = task' := Option.some.inj (found.symm.trans found')
          obtain rfl : entry = entry' := carries_unique carries carries'
          exact ⟨v, rfl⟩
      -- under a read call the call is the wire read
      have zero : ReadCaller h → c.nr = 0 := fun rc =>
        number.trans (read_of_return measured (sk.saved rc task entry found carries))
      have retPC : ReadCaller h → ∀ v, (entry.complete v).RIP.toNat = 0x4000d0 := by
        intro rc v
        rw [syscallComplete_rip, sk.saved rc task entry found carries]
        rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ctx vis
        obtain ⟨v, rfl⟩ := shown ctx vis
        exact Vis.completed measured v _ _
      · intro ctx vis inW caller
        have callerH := callerOld caller
        obtain ⟨v, rfl⟩ := shown ctx vis
        obtain ⟨h0, s0, w0, trail, pend⟩ := (walk.carried task entry found carries).1 callerH
        obtain ⟨trail', hdr, _⟩ := read call pid (zero (.inl callerH)) found carries trail
        refine ⟨h0, s0, w0, trail', ?_⟩
        rw [ite_eq_left (retPC (.inl callerH) v)]
        exact (hdr pend).2 v vis
      · intro ctx vis inW caller
        have callerH := callerOld caller
        obtain ⟨v, rfl⟩ := shown ctx vis
        obtain ⟨h0, s0, w0, trail, pend⟩ := (walk.carried task entry found carries).2 callerH
        obtain ⟨trail', _, bdy⟩ := read call pid (zero (.inr callerH)) found carries trail
        refine ⟨h0, s0, w0, trail', ?_⟩
        rw [ite_eq_left (retPC (.inr callerH) v)]
        exact (bdy pend).2 v vis
      · intro task' entry' found' carries'
        obtain ⟨old, was, held⟩ := frame.carries task' entry' found' carries'
        obtain rfl : task = old := Option.some.inj (found.symm.trans was)
        obtain rfl : entry = entry' := carries_unique carries held
        refine ⟨fun caller => ?_, fun caller => ?_⟩
        · have callerH := callerOld caller
          obtain ⟨h0, s0, w0, trail, pend⟩ := (walk.carried task entry found carries).1 callerH
          obtain ⟨trail', hdr, _⟩ :=
            read call pid (zero (.inl callerH)) found carries trail
          exact ⟨h0, s0, w0, trail', (hdr pend).1 task' found' carries'⟩
        · have callerH := callerOld caller
          obtain ⟨h0, s0, w0, trail, pend⟩ := (walk.carried task entry found carries).2 callerH
          obtain ⟨trail', _, bdy⟩ :=
            read call pid (zero (.inr callerH)) found carries trail
          exact ⟨h0, s0, w0, trail', (bdy pend).1 task' found' carries'⟩
  · -- a child is outstanding: no clause of the walk holds at the source
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ctx vis
      rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
      · cases look : locTable.lookup ctx.RIP.toNat with
        | none => exact Vis.off look _ _ _
        | some loc => exact (child ((walk.visible ctx old).noChild look)).elim
      · exact Vis.completed (Sub.Pid1Stack.measured_of_carries mi found carries) v _ _
    · intro ctx vis inW caller
      rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
      · obtain ⟨_, _, _, trail, _⟩ := walk.header ctx old inW (callerOld caller)
        exact (child trail.noChild).elim
      · obtain ⟨_, _, _, trail, _⟩ := (walk.carried task entry found carries).1 (callerOld caller)
        exact (child trail.noChild).elim
    · intro ctx vis inW caller
      rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
      · obtain ⟨_, _, _, trail, _⟩ := walk.body ctx old inW (callerOld caller)
        exact (child trail.noChild).elim
      · obtain ⟨_, _, _, trail, _⟩ := (walk.carried task entry found carries).2 (callerOld caller)
        exact (child trail.noChild).elim
    · intro task entry found carries
      obtain ⟨old, was, held⟩ := frame.carries task entry found carries
      refine ⟨fun caller => ?_, fun caller => ?_⟩
      · obtain ⟨_, _, _, trail, _⟩ := (walk.carried old entry was held).1 (callerOld caller)
        exact (child trail.noChild).elim
      · obtain ⟨_, _, _, trail, _⟩ := (walk.carried old entry was held).2 (callerOld caller)
        exact (child trail.noChild).elim

theorem Walk.other (p : Premises) (idle : IdleFrame) (read : ReadEdge) {h s w d u es}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s) (walk : Walk h s) :
    Walk (h ++ [⟨s, d, u, es⟩]) u := by
  exact Walk.other_of idle inv (p.machine inv) (skel p inv) (fun call => read inv (p.machine inv) step call)
    step notOwn walk

end ProvableZdr.Gate.Proof.Pid1Entries
