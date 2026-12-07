import ProvableZdr.Gate.Proof.Machine.KernelPc
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `CurrentKernelPc` with the PID-1 run census as a premise

`CurrentKernelPc.step` and `current_kernel_pc` (`Machine/KernelPc.lean`) take the forward
instruction census from `Pid1Phase.run_census`. These copies take it as the premise
`census : Pid1Phase.Pid1RunCensus` instead, which `Census.run_census_of_coverage
Coverage.gateTransferCoverage_local Receive.pid1VisibleKept_closed (fun i => reached_machineInv i)`
supplies. The proofs are the originals with `census` in place of `Pid1Phase.run_census`; the
private helpers of `KernelPc.lean` are reached by `privconst%`. -/

namespace ProvableZdr.Gate.Proof.QuietPid1
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

set_option quotPrecheck false
local notation "SelectedUser" =>
  privconst% ProvableZdr.Gate.Proof.Machine.KernelPc ProvableZdr.Gate.Proof.KernelPc.selected_user
local notation "NetworkSame" =>
  privconst% ProvableZdr.Gate.Proof.Machine.KernelPc ProvableZdr.Gate.Proof.KernelPc.network_same
local notation "ResumeResult" =>
  privconst% ProvableZdr.Gate.Proof.Machine.KernelPc ProvableZdr.Gate.Proof.KernelPc.resume_result
local notation "RunOtherKept" =>
  privconst% ProvableZdr.Gate.Proof.Machine.KernelPc ProvableZdr.Gate.Proof.KernelPc.run_other_kept
local notation "ScheduleIn" =>
  privconst% ProvableZdr.Gate.Proof.Machine.KernelPc ProvableZdr.Gate.Proof.KernelPc.schedule_in
local notation "ReachedNil" =>
  privconst% ProvableZdr.Gate.Proof.Machine.KernelPc ProvableZdr.Gate.Proof.KernelPc.reached_nil
local notation "ReachedSnoc" =>
  privconst% ProvableZdr.Gate.Proof.Machine.KernelPc ProvableZdr.Gate.Proof.KernelPc.reached_snoc

/-- `CurrentKernelPc.step` with the run census as a premise. -/
theorem kernelPc_step_of (census : Pid1Phase.Pid1RunCensus) {h s w d u es}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : CurrentKernelPc s) (step : Engine.step P s d = .next u es) : CurrentKernelPc u := by
  intro after
  obtain ⟨_, procs⟩ := mi.procs
  by_cases sc : s.external.current = some pid1
  · rcases old sc with sel | ⟨t, e, found, phase, rip⟩
    · obtain ⟨task, found, user⟩ := SelectedUser sel
      cases d with
      | run i =>
        cases census inv mi sel step with
        | ordinary row _ => exact .inl ⟨after, by rw [row.task]; exact sel.2⟩
        | syscall task entry found phase issued =>
          exact .inr ⟨task, entry, found, phase,
            measured_syscall_kernel_pc inv.endpoint.refined.machine sel issued.site step⟩
      | schedule tid =>
        by_cases toPid1 : tid = pid1
        · subst toPid1
          rw [VM.engine_schedule_current sc found (.inl user)] at step
          obtain ⟨rfl, _⟩ := Step.Result.next.inj step
          exact .inl sel
        · exact (KernelPc.schedule_other_current mi toPid1 step after).elim
      | reply answers => exact .inl (KernelPc.reply_current inv mi step after)
      | resume tid answers =>
        have scrub : Control.scrubContext s = some (Machine.ThreadContext.capture s) := by
          simp [Control.scrubContext, found, user, sc, guard, bind, Option.bind, pure]
        have vis := Receive.pid1VisibleKept_closed inv mi (.inr ⟨tid, answers, rfl⟩) step scrub
        obtain ⟨r, ran, rfl⟩ := ResumeResult step
        have kept := (Pid1Phase.resume_kept inv mi ran).1
        cases fu : r.kernel.task? pid1 with
        | none => simp [Control.scrubContext, fu, bind, Option.bind] at vis
        | some nt =>
          cases pn : nt.phase with
          | user => exact .inl (KernelPc.selected_of after fu pn)
          | parked c =>
            obtain ⟨prior, was, kp⟩ := kept.saved nt fu
            cases Option.some.inj (was.symm.trans found)
            rw [pn, user] at kp
            simp [Coverage.PhaseKept, Coverage.Carries] at kp
          | _ => simp [Control.scrubContext, fu, pn, bind, Option.bind] at vis
      | network id ev =>
        obtain ⟨_, tasks⟩ := NetworkSame step
        exact .inl ⟨after, by rw [tasks]; exact sel.2⟩
      | trigger id ans =>
        rw [VM.engine_trigger_unarmed id ans mi.timers.unarmed] at step
        contradiction
      | externalPipeEnd _ => external_pipe_end
      | reapExternal pid =>
        rw [reapExternal_rejected procs.parents mi.pid1.pid1Process] at step
        contradiction
    · by_cases rep : ∃ a, d = .reply a
      · obtain ⟨a, rfl⟩ := rep
        exact .inl (KernelPc.reply_current inv mi step after)
      · have other : ∀ a, d ≠ .reply a := fun a eq => rep ⟨a, eq⟩
        obtain ⟨_, found', _⟩ := pending_nonreply_frame sc found phase other step
        exact .inr ⟨t, e, found', phase, (pending_nonreply_pc sc found phase other step).trans rip⟩
  · cases d with
    | run i => exact (sc ((RunOtherKept mi sc step).selected after)).elim
    | schedule tid =>
      by_cases toPid1 : tid = pid1
      · subst toPid1
        exact .inl (ScheduleIn inv mi sc step)
      · exact (KernelPc.schedule_other_current mi toPid1 step after).elim
    | reply answers => exact .inl (KernelPc.reply_current inv mi step after)
    | resume tid answers =>
      obtain ⟨r, ran, rfl⟩ := ResumeResult step
      exact (sc ((Pid1Phase.resume_kept inv mi ran).1.selected after)).elim
    | network id ev =>
      obtain ⟨cur, _⟩ := NetworkSame step
      exact (sc (cur ▸ after)).elim
    | trigger id ans =>
      rw [VM.engine_trigger_unarmed id ans mi.timers.unarmed] at step
      contradiction
    | externalPipeEnd _ => external_pipe_end
    | reapExternal pid =>
      rw [reapExternal_rejected procs.parents mi.pid1.pid1Process] at step
      contradiction

/-- `current_kernel_pc` with the run census as a premise. -/
theorem current_kernel_pc_of (census : Pid1Phase.Pid1RunCensus) {h s w}
    (machineOf : ∀ {g t w'}, Invariant installed g t w' → MachineInv t)
    (inv : Invariant installed h s w) : CurrentKernelPc s := by
  suffices all : ∀ n {h s w}, h.length = n → Invariant installed h s w → CurrentKernelPc s from
    all _ rfl inv
  intro n
  induction n with
  | zero =>
    intro h s w len inv
    obtain rfl := List.eq_nil_of_length_eq_zero len
    obtain ⟨b, ok, loaded⟩ := ReachedNil inv.reached
    obtain ⟨_, task, found, phase⟩ := boot_pid1_process loaded
    exact fun cur => .inl (KernelPc.selected_of cur found phase)
  | succ n ih =>
    intro h s w len inv
    have ne : h ≠ [] := by rintro rfl; simp at len
    obtain ⟨g, x, rfl⟩ : ∃ g x, h = g ++ [x] :=
      ⟨h.dropLast, h.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
    obtain ⟨w0, i0⟩ := inv.prefix g.length x (by simp)
    rw [List.take_left' rfl] at i0
    obtain ⟨step, rfl⟩ := ReachedSnoc inv.reached
    exact kernelPc_step_of census i0 (machineOf i0) (ih (by simpa using len) i0) step

end ProvableZdr.Gate.Proof.QuietPid1
