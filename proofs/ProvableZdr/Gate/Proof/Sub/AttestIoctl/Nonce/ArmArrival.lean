import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.CallSetup.PhaseSessionMachine

/-! # Arrivals at the ATTEST arm

A copy of `LoadDispatchCensus.lean` (LOAD's `0x401dc5`) for the ATTEST arm's first
instruction `0x4013fd`: no linked instruction falls, branches or returns there, so a non-idle
arrival is a bounded indexed jump. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
open Spec Spec.Gate LinuxUser CallSetup Census Receive

/-- A non-idle arrival at the ATTEST arm `0x4013fd` is a bounded indexed jump (the copy of
`Receive.LoadArrivalBounded` for that target). -/
def AttestArmBounded : Prop :=
  ∀ {pre : List Edge} {e : Edge} {cursor : Cursor}, Invariant installed pre e.before cursor →
    Engine.step P e.before e.decision = .next e.after e.events →
    parentAt e.after 0x4013fd → ¬ (parentInstruction e = none ∧ parentAt e.before 0x4013fd) →
    boundedIndexedRun e

private def avoidsArm (pc : BitVec 64) : Bool := pc.toNat != 0x4013fd

/-- The LOAD arm has no static predecessor among the linked instructions.
A switch or return requires checking the dynamic target separately. -/
private def avoidsStaticArm (row : BitVec 64 × StepKind) : Bool :=
  match row.2 with
  | .sys => true
  | .ord _ np =>
    match np with
    | .fall next | .callDirect next | .callIndirect next => avoidsArm next
    | .branch target none => avoidsArm target
    | .branch target (some fall) => avoidsArm target && avoidsArm fall
    | .rep next => avoidsArm row.1 && avoidsArm next
    | .switch _ | .ret => true

set_option maxRecDepth 32768 in
private theorem staticRows : All.allEntries.all avoidsStaticArm = true := by decide +kernel

private theorem excluded {pc : BitVec 64} (row : avoidsArm pc = true)
    (same : pc = 0x4013fd) : False := by
  subst pc
  exact Bool.noConfusion row

private theorem notContinuation : savedContinuation 0x4013fd = false := by decide +kernel

private theorem selected_arm_source (sb : SwitchBounds) {h s w i u es}
    (inv : Invariant installed h s w) (mi : MachineInv s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u 0x4013fd) :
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
      | switch j => exact ⟨i, j, rfl, active, next.1, sb inv active j next.1⟩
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
      exact False.elim ((by decide : ¬ ((0x4013fd : BitVec 64).toNat < 0x400000 ∨
        0x407000 ≤ (0x4013fd : BitVec 64).toNat)) outside)
    · obtain ⟨_, call, _, _, _, _, _, frames, cont, _, pc, _⟩ := returned
      have member : (⟨call,5⟩ : CallFrame) ∈ callStack h := frames ▸ List.mem_cons_self
      have saved := live_frame_continuation member
      rw [cont, ← pc, ← Census.parentAt_selected_eq selU arrived] at saved
      exact Bool.noConfusion (notContinuation.symm.trans saved)

/-- A non-idle arrival at LOAD is a selected run at a bounded switch.
An unrecorded step could only preserve its PC or install a syscall continuation. -/
theorem attestArrivalBounded_of_switch (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (sb : SwitchBounds) : AttestArmBounded := by
  intro h e w inv step arrived moved
  cases record : parentInstruction e with
  | none => exact (moved ⟨record, parentAt_of_peer inv (rmi inv) step record arrived notContinuation⟩).elim
  | some pc =>
    obtain ⟨i, decision, active, _⟩ := parentInstruction_source record
    rcases e with ⟨s,d,u,es⟩
    change d = .run i at decision
    subst d
    exact selected_arm_source sb inv (rmi inv) active step arrived

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
