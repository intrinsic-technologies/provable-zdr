import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.CallSetup.PhaseSessionMachine

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser CallSetup Census

private def avoidsLoad (pc : BitVec 64) : Bool := pc.toNat != 0x401dc5

/-- The LOAD arm has no static predecessor among the linked instructions.
A switch or return requires checking the dynamic target separately. -/
private def avoidsStaticLoad (row : BitVec 64 × StepKind) : Bool :=
  match row.2 with
  | .sys => true
  | .ord _ np =>
    match np with
    | .fall next | .callDirect next | .callIndirect next => avoidsLoad next
    | .branch target none => avoidsLoad target
    | .branch target (some fall) => avoidsLoad target && avoidsLoad fall
    | .rep next => avoidsLoad row.1 && avoidsLoad next
    | .switch _ | .ret => true

set_option maxRecDepth 32768 in
private theorem staticRows : All.allEntries.all avoidsStaticLoad = true := by decide +kernel

private theorem excluded {pc : BitVec 64} (row : avoidsLoad pc = true)
    (same : pc = 0x401dc5) : False := by
  subst pc
  exact Bool.noConfusion row

private theorem notContinuation : savedContinuation 0x401dc5 = false := by decide +kernel

private theorem selected_load_source {h s w i u es}
    (inv : Invariant installed h s w) (mi : MachineInv s) (active : Control.selected s)
    (bound : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u 0x401dc5) :
    boundedIndexedRun ⟨s,.run i,u,es⟩ := by
  rcases inv.endpoint.refined.machine.control active with gate | live
  · obtain ⟨kind, member, spec⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
    have checked := List.all_eq_true.mp staticRows (s.RIP,kind) member
    have actual := spec inv active rfl step
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := actual
      obtain ⟨ctx, seen, _⟩ := arrived
      simp [Control.scrubContext, found, phase, bind, Option.bind] at seen
    | ord se np =>
      have nextSelected : Control.selected u :=
        ⟨actual.1.current.trans active.1, by rw [actual.1.task]; exact active.2⟩
      have dest := (Census.parentAt_selected_eq nextSelected arrived).symm
      have next := actual.2.2
      cases np with
      | fall pc => exact (excluded checked (next.1.symm.trans dest)).elim
      | callDirect pc => exact (excluded checked (next.1.symm.trans dest)).elim
      | callIndirect pc => exact (excluded checked (next.1.symm.trans dest)).elim
      | branch target fall =>
        rcases next.2.2.2.2 with hit | ⟨fl, eq, hit, _⟩
        · cases fall with
          | none => exact (excluded checked (hit.symm.trans dest)).elim
          | some fl => exact (excluded (Bool.and_eq_true_iff.mp checked).1 (hit.symm.trans dest)).elim
        · subst fall
          exact (excluded (Bool.and_eq_true_iff.mp checked).2 (hit.symm.trans dest)).elim
      | rep pc =>
        obtain ⟨stay, fall⟩ := Bool.and_eq_true_iff.mp checked
        rcases next.2.2.2 with hit | hit
        · exact (excluded stay (hit.symm.trans dest)).elim
        · exact (excluded fall (hit.symm.trans dest)).elim
      | switch j => exact ⟨i, j, rfl, active, next.1, bound j next.1⟩
      | ret =>
        obtain ⟨lo, hi, opcode⟩ := next.1
        obtain ⟨pre, _, liveFrames, aligned⟩ := mi.pid1Stack.frames
        obtain ⟨f, tail, frames, top⟩ := aligned active lo hi opcode
        have member : f ∈ callStack pre := frames ▸ List.mem_cons_self
        have saved := live_frame_continuation member
        have cont : u.RIP = f.continuation := next.2.trans ((liveFrames f member).stackTop_eq active top)
        rw [← cont, dest] at saved
        exact Bool.noConfusion (notContinuation.symm.trans saved)
  · obtain ⟨_, _, selU, inside | returned⟩ := LiveCryptoDF.liveCrypto_step_stack inv live active step
    · have dest := (Census.parentAt_selected_eq selU arrived).symm
      have outside := inside.2.1
      rw [dest] at outside
      exact False.elim ((by decide : ¬ ((0x401dc5 : BitVec 64).toNat < 0x400000 ∨
        0x407000 ≤ (0x401dc5 : BitVec 64).toNat)) outside)
    · obtain ⟨_, call, _, _, _, _, _, frames, cont, _, pc, _⟩ := returned
      have member : (⟨call,5⟩ : CallFrame) ∈ callStack h := frames ▸ List.mem_cons_self
      have saved := live_frame_continuation member
      rw [cont, ← pc, ← Census.parentAt_selected_eq selU arrived] at saved
      exact Bool.noConfusion (notContinuation.symm.trans saved)

/-- A non-idle arrival at LOAD is a selected run at a bounded switch.
An unrecorded step could only preserve its PC or install a syscall continuation. -/
theorem loadArrivalBounded_of_switch (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (sb : SwitchBounds) : LoadArrivalBounded := by
  intro h e w inv step arrived moved
  cases record : parentInstruction e with
  | none => exact (moved ⟨record, parentAt_of_peer inv (rmi inv) step record arrived notContinuation⟩).elim
  | some pc =>
    obtain ⟨i, decision, active, _⟩ := parentInstruction_source record
    rcases e with ⟨s,d,u,es⟩
    change d = .run i at decision
    subst d
    exact selected_load_source inv (rmi inv) active (fun j pc => sb inv active j pc) step arrived

/-- A non-idle arrival at LOAD from an archived source, from the machine invariants and
transfers before that source. -/
theorem loadArrivalBounded_on {pre : List Edge} {e : Edge} {cursor : Cursor}
    (machine : ∀ x ∈ pre, MachineInv x.before) (mi : MachineInv e.before) (transfers : PriorTransfers pre)
    (inv : Invariant installed pre e.before cursor) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (arrived : parentAt e.after 0x401dc5) (moved : ¬ (parentInstruction e = none ∧ parentAt e.before 0x401dc5)) :
    boundedIndexedRun e := by
  cases record : parentInstruction e with
  | none => exact (moved ⟨record, parentAt_of_peer inv mi step record arrived notContinuation⟩).elim
  | some pc =>
    obtain ⟨i, decision, active, _⟩ := parentInstruction_source record
    rcases e with ⟨s,d,u,es⟩
    change d = .run i at decision
    subst d
    exact selected_load_source inv mi active
      (fun j atPC => Census.switch_bound_of_prior_local pid1VisibleKept_closed machine transfers inv active j atPC)
      step arrived

/-- LOAD's session register from the transfers and machine invariants of this history alone. -/
theorem load_session_on {h s w} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x401dd2) :
    s.regValue .rbx = 0x44e040 := by
  apply load_session_at inv active pc
  · apply load_dispatch_arrival_on transfers inv
    intro pre e post cursor split src step arrived moved
    subst split
    exact loadArrivalBounded_on (fun x mem => machine x (List.mem_append_left _ mem)) (machine e (by simp))
      transfers.prefix src step arrived moved
  · intro front x back c split invX selx ipx
    subst split
    exact gate_phase_session_on transfers.prefix (fun y mem => machine y (List.mem_append_left _ mem)) invX selx ipx

theorem loadSessionIn_of_machine {h} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before) :
    LoadSessionIn h := by
  intro pre post s w split inv sel pc
  subst split
  exact load_session_on transfers.prefix (fun x mem => machine x (List.mem_append_left _ mem)) inv sel pc

end ProvableZdr.Gate.Proof.Receive
