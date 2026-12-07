import ProvableZdr.Gate.Proof.Machine.Cut.TerminalPause
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Proof.Machine.Cut.PauseArrival
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run

/-! # `MachineCuts.terminalPause` across a PID-1 instruction

A selected PID-1 instruction leaves PID 1 in user mode or pending at the entry its `SYSCALL` saves
(`Census.run_pid1_direct`); it never parks PID 1. So a terminal-pause context of the target is

* PID 1 selected in the final wipe or the pause loop: `pause_arrival` puts the instruction at
  `0x4000a4` (the SUB before the terminal REP, `PauseSubGuard`) or in the cut;
* a pending `pause` (34): the measured row of the `SYSCALL` is `0x4000ae`, in the cut, or the
  child's `0x4001b4`, which PID 1 never runs (`Pid1ChildPauseUnrun`).

An instruction keeps the file system (`KernelFrame.run`), and a quiet edge keeps the monitor's
truncation and phase. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

/-- F3. PID 1 selected at `0x4000a4`, the SUB before the terminal REP, is at the
pause guard. -/
def PauseSubGuard : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s → s.RIP = 0x4000a4 →
    Control.PauseGuard h s

/-- F4. PID 1 never runs the child's `pause` SYSCALL at `0x4001b4`. -/
def Pid1ChildPauseUnrun : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → MachineInv s → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat ≠ 0x4001b4

namespace TerminalPauseRun

private theorem pause_rows {pc : BitVec 64}
    (row : (pc.toNat, (34 : BitVec 64).toNat) ∈ Coverage.syscallRows) :
    pc.toNat = 0x4000ae ∨ pc.toNat = 0x4001b4 := by
  simp [Coverage.syscallRows] at row
  omega

/-- PID 1 selected at `0x4000a4` or in the cut is at the pause guard. -/
theorem source_guard {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (f3 : PauseSubGuard) (sel : Control.selected s)
    (src : s.RIP.toNat = 0x4000a4 ∨ s.RIP.toNat = 0x4000a7 ∨ s.RIP.toNat = 0x4000a9 ∨
      s.RIP.toNat = 0x4000ae ∨ s.RIP.toNat = 0x4000b0) :
    Control.PauseGuard h s := by
  rcases src with a4 | a7 | loop
  · exact f3 inv mi sel (BitVec.eq_of_toNat_eq (by simpa using a4))
  · apply inv.endpoint.refined.machine.scrub.pauseGuard
    refine .inl ⟨_, Control.activeContext sel.1 sel.2, .inl ?_⟩
    change s.RIP = 0x4000a7
    exact BitVec.eq_of_toNat_eq (by simpa using a7)
  · apply inv.endpoint.refined.machine.scrub.pauseGuard
    refine .inl ⟨_, Control.activeContext sel.1 sel.2, .inr ?_⟩
    change s.RIP.toNat ∈ ReleasePC.pauseLoop
    simp only [ReleasePC.pauseLoop, List.mem_cons, List.not_mem_nil, or_false]
    omega

end TerminalPauseRun

open TerminalPauseRun in
/-- Through a selected PID-1 instruction, a terminal-pause context of the target puts the source at
the pause guard. -/
theorem pauseGuard_of_run {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (target : MachineInv u) (sb : SwitchBounds)
    (aligned : Pid1Phase.RetSuccessor s →
      ∃ f older, callStack h = f :: older ∧ stackPtr s = f.slot ∧ SlotSaved s f)
    (f3 : PauseSubGuard) (f4 : Pid1ChildPauseUnrun)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (context : TerminalPauseContext u) : Control.PauseGuard h s := by
  rcases context with ⟨ctx, found, pc⟩ | ⟨t, entry, found, pend, nr⟩
  · unfold Control.scrubContext at found
    cases ht : u.external.task? pid1 with
    | none => simp [ht, bind, Option.bind] at found
    | some t =>
      cases hp : t.phase with
      | user =>
        have cur : u.external.current = some pid1 := by
          cases hc : u.external.current == some pid1 <;>
            simp_all [bind, Option.bind, guard, failure, Alternative.failure, pure]
        have eq : Machine.ThreadContext.capture u = ctx := by
          simp_all [bind, Option.bind, guard, pure]
        have selu : Control.selected u := ⟨cur, by simp [ht, hp, Task.Phase.isUser]⟩
        rw [← eq] at pc
        change u.RIP.toNat ∈ _ at pc
        have inside : u.RIP.toNat ∈ pausePCs := by
          simpa only [pausePCs, ReleasePC.pauseLoop] using pc
        have src := pause_arrival inv sb aligned sel step selu inside
        simp only [pauseSources, List.mem_cons, List.not_mem_nil, or_false] at src
        exact source_guard inv mi f3 sel (by omega)
      | parked c =>
        rcases Census.run_pid1_direct inv sel step t ht with
          user | ⟨_, p, _⟩ | ⟨_, p⟩ | ⟨_, p⟩ <;> simp [hp] at *
      | _ => simp [ht, hp, bind, Option.bind] at found
  · have phase : t.phase = .syscall entry := by
      cases hp : t.phase <;> simp [hp, Task.Phase.syscallEntry?] at pend
      rw [pend]
    rcases Census.run_pid1_direct inv sel step t found with
      user | ⟨e', p, issued⟩ | ⟨_, p⟩ | ⟨_, p⟩
    · rw [phase] at user; cases user
    · rw [phase] at p
      cases p
      obtain ⟨pc, ret, regs, _⟩ := target.pid1Ctx.pending found phase
      have same : BitVec.add pc 2 = BitVec.add s.RIP 2 := ret.symm.trans issued.ret
      have pcEq : pc.toNat = s.RIP.toNat := by
        have t := congrArg BitVec.toNat same
        have lo : pc.toNat < 18446744073709551616 := pc.isLt
        have hi : s.RIP.toNat < 18446744073709551616 := s.RIP.isLt
        simp only [BitVec.add_eq, BitVec.toNat_add] at t
        simp at t
        omega
      have row := regs.row
      rw [nr, pcEq] at row
      rcases pause_rows row with ae | child
      · exact source_guard inv mi f3 sel (by omega)
      · exact (f4 inv mi sel step child).elim
    · rw [phase] at p; cases p
    · rw [phase] at p; cases p

/-- `MachineCuts.terminalPause` at the target of a quiet selected PID-1 instruction. -/
theorem terminalPause_of_run {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (target : MachineInv u) (quiet : NoEmission h s (.run i) u es) (sb : SwitchBounds)
    (aligned : Pid1Phase.RetSuccessor s →
      ∃ f older, callStack h = f :: older ∧ stackPtr s = f.slot ∧ SlotSaved s f)
    (f3 : PauseSubGuard) (f4 : Pid1ChildPauseUnrun)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    TerminalPauseContext u → TerminalPauseGuard installed (h ++ [Edge.mk s (.run i) u es]) u := by
  intro context
  have guard := pauseGuard_of_run inv mi target sb aligned f3 f4 sel step context
  have files : u.external.fileSystem = s.external.fileSystem := (KernelFrame.run mi step).files.filesystem
  have mon : monAt installed (h ++ [Edge.mk s (.run i) u es]) =
      {monAt installed h with pos := (monAt installed h).pos + 1} := quiet.2.2.2.2
  unfold Control.PauseGuard at guard
  unfold TerminalPauseGuard
  rw [mon]
  rcases guard with missing | ⟨attempted, paused⟩
  · exact .inl (by rw [files]; exact missing)
  · exact .inr ⟨attempted, paused⟩

/-- `MachineCuts.terminalPause` at the target of every quiet accepted decision. The frame case needs
the wait kind of a blocked PID-1 pause (`waits`) and the inode clause (`inode`); the instruction
case needs F3 and F4. -/
theorem terminalPause_step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (target : MachineInv u) (quiet : NoEmission h s d u es) (step : Engine.step P s d = .next u es)
    (waits : PauseWaits s)
    (inode : Control.PauseGuardCut s → s.external.fileSystem.contents.get? 7 = none →
      u.external.fileSystem.contents.get? 7 = none)
    (sb : SwitchBounds)
    (aligned : Control.selected s → Pid1Phase.RetSuccessor s →
      ∃ f older, callStack h = f :: older ∧ stackPtr s = f.slot ∧ SlotSaved s f)
    (f3 : PauseSubGuard) (f4 : Pid1ChildPauseUnrun) :
    TerminalPauseContext u → TerminalPauseGuard installed (h ++ [Edge.mk s d u es]) u := by
  by_cases run : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, sel⟩ := run
    exact terminalPause_of_run inv mi target quiet sb (aligned sel) f3 f4 sel step
  · have idle : ∀ i, d = .run i → ¬ Control.selected s := fun i eq sel => run ⟨i, eq, sel⟩
    exact terminalPause_of_frame inv mi waits quiet (ctxFrame_of_idle inv mi idle step) inode

end ProvableZdr.Gate.Proof.Cut
