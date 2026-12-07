import ProvableZdr.Gate.Proof.Machine.PauseAbsorbed
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `MachineCuts.terminalPause` across a decision that is not a PID-1 instruction

`cut_arrival` needs `TerminalPauseContext u → TerminalPauseGuard (h ++ [e]) u`. On a decision
framed by `Coverage.CtxFrame` (every decision except a PID-1 instruction), a terminal-pause context
of the target comes from one of the source:

* a live or parked context in the final wipe or the pause loop is the source's scrub context;
* a carried entry completed into the loop returns to `0x4000b0`, so it is the measured `pause`
  (34) row, pending or blocked at the source;
* a pending pause of the target was pending or blocked at the source.

So the source is at `Control.PauseGuardCut`, and the scrub field of the invariant gives the guard.
A quiet edge keeps the monitor's truncation and phase. The inode clause is a hypothesis
(`inode`), and so is the wait kind of a blocked PID-1 pause (`PauseWaits`). -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- PID 1 blocked in `pause` (34) waits on `.pause`. -/
def PauseWaits (s : KernelState) : Prop :=
  ∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
    Engine.syscallNumber entry.context = 34 → wait = .pause

namespace TerminalPause

private theorem ret_check :
    syscallPCs.all (fun pc => !(decide ((BitVec.add pc 2).toNat ∈ 0x4000a7 :: ReleasePC.pauseLoop)) ||
      (pc == 0x4000ae)) = true := by decide +kernel

private theorem ae_row {nr : Nat} (mem : ((0x4000ae : BitVec 64).toNat, nr) ∈ Coverage.syscallRows) :
    nr = 34 := by
  simp [Coverage.syscallRows] at mem
  omega

/-- A measured entry that returns into the final wipe or the pause loop is `pause`. -/
theorem measured_pause {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (ret : entry.returnPoint.rip.toNat ∈ 0x4000a7 :: ReleasePC.pauseLoop) :
    Engine.syscallNumber entry.context = 34 := by
  obtain ⟨pc, eq, regs, _⟩ := measured
  have check := List.all_eq_true.mp ret_check pc regs.site
  rw [← eq] at check
  simp only [ret, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at check
  subst check
  have nr := ae_row regs.row
  apply BitVec.eq_of_toNat_eq
  simpa using nr

private theorem cut_pc {x : BitVec 64} (mem : x.toNat ∈ 0x4000a7 :: ReleasePC.pauseLoop) :
    x = 0x4000a7 ∨ x.toNat ∈ ReleasePC.pauseLoop := by
  rcases List.mem_cons.mp mem with eq | loop
  · exact .inl (BitVec.eq_of_toNat_eq (by simpa using eq))
  · exact .inr loop

private theorem scrub_parked {s : KernelState} {task : Task} {ctx : Machine.ThreadContext}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .parked ctx) :
    Control.scrubContext s = some ctx := by
  simp [Control.scrubContext, found, phase, bind, Option.bind, pure]

/-- A carried PID-1 entry that returns into the wipe or the loop puts the source at the cut. -/
theorem carried_cut {s : KernelState} (mi : MachineInv s) (waits : PauseWaits s) {task : Task}
    {entry : SyscallEntry} (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry)
    (ret : entry.returnPoint.rip.toNat ∈ 0x4000a7 :: ReleasePC.pauseLoop) :
    Control.PauseGuardCut s := by
  rcases carries with pending | ⟨wait, blocked⟩ | ⟨code, interrupted⟩
  · exact .inr ⟨task, entry, found, .inl pending, measured_pause (mi.pid1Ctx.pending found pending) ret⟩
  · have nr := measured_pause (mi.pid1Ctx.blocked found blocked) ret
    have w := waits task entry wait found blocked nr
    subst w
    exact .inr ⟨task, entry, found, .inr blocked, nr⟩
  · have saved := mi.pid1Ctx.2 task found
    rw [interrupted] at saved
    exact saved.elim

/-- A context held by the source in the wipe or the loop puts the source at the cut. -/
theorem source_cut {s : KernelState} (mi : MachineInv s) (waits : PauseWaits s)
    {ctx : Machine.ThreadContext} (held : Coverage.Source s ctx)
    (pc : ctx.RIP.toNat ∈ 0x4000a7 :: ReleasePC.pauseLoop) : Control.PauseGuardCut s := by
  rcases held with ⟨sels, rfl⟩ | ⟨task, found, phase⟩ | ⟨task, entry, v, found, carries, rfl⟩
  · exact .inl ⟨_, Control.activeContext sels.1 sels.2, cut_pc pc⟩
  · exact .inl ⟨ctx, scrub_parked found phase, cut_pc pc⟩
  · exact carried_cut mi waits found carries pc

end TerminalPause

open TerminalPause in
/-- Through a framed decision, a terminal-pause context of the target puts the source at the cut. -/
theorem pauseCut_of_frame {s u : KernelState} (mi : MachineInv s) (waits : PauseWaits s)
    (frame : Coverage.CtxFrame s u) (context : TerminalPauseContext u) : Control.PauseGuardCut s := by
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
        obtain ⟨c', held, rip, _⟩ := frame.live selu
        rw [← eq] at pc
        change u.RIP.toNat ∈ _ at pc
        rw [rip] at pc
        exact source_cut mi waits held pc
      | parked c =>
        have eq : c = ctx := by simpa [ht, hp, bind, Option.bind, pure] using found
        subst eq
        obtain ⟨old, was, kept | ⟨sels, parked⟩⟩ := frame.task t ht
        · rw [hp] at kept
          rcases kept with same | ⟨entry, v, carries, rfl⟩
          · exact .inl ⟨c, scrub_parked was same, cut_pc pc⟩
          · exact carried_cut mi waits was carries pc
        · rw [hp] at parked
          cases parked
          exact .inl ⟨_, Control.activeContext sels.1 sels.2, cut_pc pc⟩
      | _ => simp [ht, hp, bind, Option.bind] at found
  · have phase : t.phase = .syscall entry := by
      cases hp : t.phase <;> simp [hp, Task.Phase.syscallEntry?] at pend
      rw [pend]
    obtain ⟨old, was, kept | ⟨_, parked⟩⟩ := frame.task t found
    · rw [phase] at kept
      rcases kept with pending | ⟨wait, blocked⟩
      · exact .inr ⟨old, entry, was, .inl pending, nr⟩
      · have w := waits old entry wait was blocked nr
        subst w
        exact .inr ⟨old, entry, was, .inr blocked, nr⟩
    · rw [phase] at parked
      cases parked

/-- `MachineCuts.terminalPause` at the target of a quiet framed decision. -/
theorem terminalPause_of_frame {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (waits : PauseWaits s) (quiet : NoEmission h s d u es) (frame : Coverage.CtxFrame s u)
    (inode : Control.PauseGuardCut s → s.external.fileSystem.contents.get? 7 = none →
      u.external.fileSystem.contents.get? 7 = none) :
    TerminalPauseContext u → TerminalPauseGuard installed (h ++ [Edge.mk s d u es]) u := by
  intro context
  have cut := pauseCut_of_frame mi waits frame context
  have guard := inv.endpoint.refined.machine.scrub.pauseGuard cut
  have mon : monAt installed (h ++ [Edge.mk s d u es]) =
      {monAt installed h with pos := (monAt installed h).pos + 1} := quiet.2.2.2.2
  unfold Control.PauseGuard at guard
  unfold TerminalPauseGuard
  rw [mon]
  rcases guard with missing | ⟨attempted, paused⟩
  · exact .inl (inode cut missing)
  · exact .inr ⟨attempted, paused⟩

/-- Copy of `PauseAbsorbed`'s private network frame. -/
private theorem network_frame {s u : KernelState} {id ev es}
    (step : Engine.step P s (.network id ev) = .next u es) : Coverage.CtxFrame s u := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
  have tasks : u.external.task? pid1 = s.external.task? pid1 := by
    have h := congrArg (fun z : KernelState => z.external.tasks.get? pid1) view
    simpa [EngineProjection.withoutNetworkObjects, KernelData.task?] using h
  have cur : u.external.current = s.external.current := by
    have h := congrArg (fun z : KernelState => z.external.current) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have cap : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
    have h := congrArg Machine.ThreadContext.capture view
    simpa [EngineProjection.withoutNetworkObjects] using h
  exact Coverage.CtxFrame.of_same tasks cur cap

/-- Every accepted decision other than a PID-1 instruction is framed. -/
theorem ctxFrame_of_idle {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (idle : ∀ i, d = .run i → ¬ Control.selected s) (step : Engine.step P s d = .next u es) :
    Coverage.CtxFrame s u := by
  cases d with
  | run i => exact Pid1Phase.run_other inv mi (idle i rfl) step
  | schedule tid => exact Pid1Phase.schedule inv mi step
  | reply answers => exact Pid1Phase.reply inv mi step
  | resume tid answers => exact Pid1Phase.resume inv mi step
  | network id ev => exact network_frame step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

end ProvableZdr.Gate.Proof.Cut
