import ProvableZdr.Gate.Proof.Machine.TransferPropositions
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.Proof.Machine.Pid1Phase

/-! # `GateTransferCoverage` from the machine invariant

Every edge that is not an instruction of PID 1 is classified from the `pid1Ctx` field and the
edge's context frame (`Pid1Phase`): PID 1's program counter is where it was, or the continuation
of a measured `SYSCALL`. PID 1's own instructions are an instance of the shared forward census
(`Pid1Phase.run_census`), with the RET case as `RetTransfer`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

namespace Coverage

/-- A gate RET pops a measured CALL continuation. The slot and its top-of-stack
alignment come from the same witness of the state-only machine stack field. -/
theorem retTransfer_of_machineStack : RetTransfer := by
  rintro h w ⟨s, d, u, es⟩ target i inv mi ran decision active ⟨lo, hi, opcode⟩ arrived
  change d = .run i at decision
  subst d
  change Engine.step P s (.run i) = .next u es at ran
  obtain ⟨history, _, live, aligned⟩ := mi.pid1Stack.frames
  obtain ⟨frame, tail, stack, top⟩ := aligned active lo hi opcode
  have member : frame ∈ callStack history := stack ▸ List.mem_cons_self
  obtain ⟨rip, _, kernel⟩ := gate_ret_step inv.endpoint.refined.machine active lo hi opcode ran
  change u.external = s.external at kernel
  have selected : Control.selected u := by simpa only [Control.selected, kernel] using active
  obtain ⟨ctx, observed, addr⟩ := arrived
  obtain rfl := Option.some.inj ((Control.activeContext selected.1 selected.2).symm.trans observed)
  change u.RIP = target at addr
  have dest := rip.trans ((live frame member).stackTop_eq active top)
  apply GateArrival.continuation
  rw [← addr, dest]
  exact live_frame_continuation member

/-- The classification of one accepted edge, with the selected-run case for this edge only. -/
theorem transferAt_of_run {h : List Edge} {w : Cursor} {e : Edge}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (run : ∀ {target : BitVec 64} {i : StepInputs}, e.decision = .run i → Control.selected e.before →
      ¬ Control.LiveCrypto h e.before → 0x400000 < target.toNat → target.toNat < 0x407000 →
      parentAt e.after target → GateArrival e target)
    (step : Engine.step P e.before e.decision = .next e.after e.events) : GateTransferAt h e := by
  intro target live noNetwork noTrigger lo hi arrived
  have ran := step
  cases decision : e.decision with
  | run i =>
    rw [decision] at ran
    by_cases selected : Control.selected e.before
    · exact run decision selected live lo hi arrived
    · exact GateArrival.of_frame mi.pid1Ctx (Pid1Phase.run_other inv mi selected ran)
        (parentInstruction_unselected selected) arrived
  | reply answers =>
    rw [decision] at ran
    exact GateArrival.of_frame mi.pid1Ctx (Pid1Phase.reply inv mi ran)
      (parentInstruction_nonrun (by rw [decision]; intro i eq; cases eq)) arrived
  | resume tid answers =>
    rw [decision] at ran
    exact GateArrival.of_frame mi.pid1Ctx (Pid1Phase.resume inv mi ran)
      (parentInstruction_nonrun (by rw [decision]; intro i eq; cases eq)) arrived
  | schedule tid =>
    rw [decision] at ran
    exact GateArrival.of_frame mi.pid1Ctx (Pid1Phase.schedule inv mi ran)
      (parentInstruction_nonrun (by rw [decision]; intro i eq; cases eq)) arrived
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [decision] at ran
    exact (Pid1Phase.reapExternal inv mi ran).elim
  | network id a => exact (noNetwork id a decision).elim
  | trigger file answers => exact (noTrigger file answers decision).elim

/-- A history's classification extends by the classification of its last edge. -/
theorem PriorTransfers.snoc {h : List Edge} {e : Edge} (past : PriorTransfers h)
    (last : GateTransferAt h e) : PriorTransfers (h ++ [e]) := by
  intro pre x post split
  rcases List.eq_nil_or_concat post with rfl | ⟨init, final, rfl⟩
  · obtain ⟨rfl, same⟩ := List.append_inj' split rfl
    cases same
    intro target
    exact last
  · have split' : h ++ [e] = (pre ++ x :: init) ++ [final] := by
      rw [split]; simp
    obtain ⟨whole, _⟩ := List.append_inj' split' rfl
    intro target
    exact past whole

/-- The boot case of the joint history induction. -/
theorem transfers_boot : PriorTransfers ([] : List Edge) := by
  intro pre e post split
  cases pre <;> cases split

end Coverage

end ProvableZdr.Gate.Proof
