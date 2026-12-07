import ProvableZdr.Gate.Proof.Sub.ChildAssembly.EntryFirst
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.LaunchActive
import ProvableZdr.Gate.Contracts.CallSetup.LastRelative
import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.Cleanup.History

/-! # `ParentSkipsChildArm` from the PID-1 flag fact at the fork's zero branch

PID 1's visible context never shows the child arm `0x404444`. Take its last arrival there
(`child_arm_source`, from coverage: the only transfer into `0x404444` is the JE at `0x4037b3`; the
jump before it lands at `0x404b5d`). Then:
* the arrival is no selected PID-1 instruction (a reply, resume, schedule or another task's
  step): such an edge shows only contexts already visible before it or completed syscall entries,
  whose return point (a syscall PC plus 2) is never `0x404444` (`nonOwn_arrival`);
* it is PID 1's JE with a child outstanding: after it PID 1 is selected at `0x404444`, outside the
  windows a parent with an outstanding child runs in (`Cleanup.parent_outstanding_skips_child_store`);
* it is PID 1's JE with no child outstanding: the JE falls through unless ZF, and ZF is clear there
  by the premise `ParentForkFlags`. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Pid1OpenSites.Launch
open X86 X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

/-- Premise (fork completion): when PID 1 executes the JE at `0x4037b3` (after TEST RAX,RAX at
`0x4037aa` and JS at `0x4037ad` on the fork wrapper's result) with no child outstanding, ZF is
clear because the parent's fork result is never 0 and a negative result takes the JS. -/
def ParentForkFlags : Prop :=
  ∀ {h w} {e : Edge}, Invariant installed h e.before w → outstandingChild h = none →
    parentInstruction e = some (0x4037b3 : BitVec 64) →
    (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF = false

namespace ChildArmProof

private theorem no_syscall_nat : ∀ n ∈ Coverage.syscallRows.map Prod.fst, n + 2 ≠ 0x404444 := by
  decide +kernel

/-- No syscall return point is `0x404444`. -/
private theorem no_syscall_return {q : BitVec 64} (m : q ∈ syscallPCs)
    (rip : BitVec.add q 2 = (0x404444 : BitVec 64)) : False := by
  have t := congrArg BitVec.toNat rip
  change (q + 2).toNat = (0x404444 : BitVec 64).toNat at t
  rw [BitVec.toNat_add] at t
  have lt := q.isLt
  have lit : (0x404444 : BitVec 64).toNat = 0x404444 := rfl
  have two : (2 : BitVec 64).toNat = 2 := rfl
  have pow : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [lit, two, pow] at t
  rw [pow] at lt
  exact no_syscall_nat _ (PostFork.sys_toNat m) (by omega)

/-- An edge that is no selected PID-1 instruction does not newly show `0x404444`. -/
theorem nonOwn_arrival {pre v} {e : Edge} (src : Invariant installed pre e.before v)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (notOwn : ∀ i, e.decision = .run i → ¬ Control.selected e.before)
    (notBefore : ¬ parentAt e.before 0x404444) : ¬ parentAt e.after 0x404444 := by
  rintro ⟨ctx, sc, rip⟩
  have mi := reached_machineInv src
  rcases (Census.nonPid1Frame_step Sub.Pid1Stack.handlers src mi step notOwn).1.visible ctx sc with
    was | ⟨o, entry, val, found, carries, rfl⟩
  · exact notBefore ⟨ctx, was, rip⟩
  · obtain ⟨pc, ret, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
    rw [Census.syscallComplete_rip, ret] at rip
    exact no_syscall_return regs.site rip

/-- The last arrival of PID 1's visible context at `0x404444` is an edge from machine RIP
`0x4037b3`: coverage admits only the JE there, since the instruction before `0x404444` is a JMP
to `0x404b5d` (the draft `Cleanup.last_child_setter_source`). -/
theorem child_arm_source {h s w} (inv : Invariant installed h s w) (atSetter : parentAt s 0x404444) :
    ∃ pre e tail v, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ parentAt e.after 0x404444 ∧
      ¬idleAt e 0x404444 ∧ e.before.RIP = 0x4037b3 := by
  obtain ⟨pre, e, tail, v, hist, src, step, pos, changed, _, origin⟩ :=
    last_relative_arrival Coverage.gateTransferCoverage_local inv
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) atSetter
  refine ⟨pre, e, tail, v, hist, src, step, pos, fun idle => changed ⟨idle.1, idle.2.1⟩, ?_⟩
  rcases origin with ⟨pc, record, _, adj⟩ | direct
  · obtain ⟨i, choice, sel, ip⟩ := parentInstruction_source record
    have prev : previousStart 0x404444 = some 0x40443f := by decide +kernel
    have jump : e.before.RIP = 0x40443f :=
      ip.trans (BitVec.toNat_inj.mp (Option.some.inj (adj.symm.trans prev)))
    rw [choice] at step
    obtain ⟨ext, _, dest | ⟨bad, _⟩⟩ := (JumpForm.jmp32 0x719).step src.endpoint.refined.machine sel
      (by rw [jump]; decide) (by rw [jump]; decide) (by rw [jump]; decide +kernel) step
    · have active : Control.selected e.after := by simpa only [Control.selected, ext] using sel
      obtain ⟨ctx, found, ip'⟩ := pos
      cases Option.some.inj ((Control.activeContext active.1 active.2).symm.trans found)
      change e.after.RIP = 0x404444 at ip'
      rw [jump, ip'] at dest
      have tgt : (JumpForm.jmp32 0x719).target 0x40443f = (0x404b5d : BitVec 64) := by decide +kernel
      rw [tgt] at dest
      exact absurd dest (by decide +kernel)
    · exact absurd bad (by decide)
  · change e.before.RIP.toNat ∈ gateDirectSources 0x404444 at direct
    rw [show gateDirectSources 0x404444 = [0x4037b3] by decide +kernel] at direct
    exact BitVec.toNat_inj.mp (List.mem_singleton.mp direct)

end ChildArmProof

open ChildArmProof in
/-- **`ParentSkipsChildArm`** from the open flag premise `ParentForkFlags`. -/
theorem parentSkipsChildArm (flags : ParentForkFlags) : ParentSkipsChildArm := by
  intro h s w inv atS
  obtain ⟨pre, e, tail, v, hist, src, step, pos, changed, atBranch⟩ := child_arm_source inv atS
  subst hist
  cases record : parentInstruction e with
  | none =>
    refine nonOwn_arrival src step (fun i run sel => ?_) (fun before => changed ⟨record, before, pos⟩)
      pos
    simp [parentInstruction, run, sel.1, sel.2] at record
  | some addr =>
    obtain ⟨i, run, active, srcPC⟩ := parentInstruction_source record
    have record' : parentInstruction e = some (0x4037b3 : BitVec 64) := by
      rw [record, ← srcPC, atBranch]
    rw [run] at step
    obtain ⟨ext, dest⟩ := Cleanup.fork_zero_run src active atBranch step
    have selected : Control.selected e.after := by
      simpa only [Control.selected, ext] using active
    obtain ⟨ctx, found, pc⟩ := pos
    cases Option.some.inj ((Control.activeContext selected.1 selected.2).symm.trans found)
    change e.after.RIP = 0x404444 at pc
    cases child : outstandingChild (pre ++ [e]) with
    | some tid =>
      obtain ⟨c, after⟩ := Cleanup.archived_edge_successor inv
      exact Cleanup.parent_outstanding_skips_child_store after selected child pc
    | none =>
      have visible : ∀ x ∈ [e], ∃ pc, parentAt x.before pc := by
        intro x member
        cases List.mem_singleton.mp member
        exact ⟨_, _, Control.activeContext active.1 active.2, rfl⟩
      have prior := (outstanding_visible_suffix visible).symm.trans child
      have zero := flags src prior record'
      rw [zero, pc] at dest
      contradiction

/-- `PostForkNumbers` from the open flag premise alone. -/
theorem postForkNumbers_of_flags (flags : ParentForkFlags) : PostForkNumbers :=
  postForkNumbers' (parentSkipsChildArm flags)

/-- `LaunchActive` from `LaunchStarting` and the open flag premise alone. -/
theorem launchActive_of_flags (starting : LaunchStarting) (flags : ParentForkFlags) : LaunchActive :=
  launchActive_of starting (postForkNumbers_of_flags flags)

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
