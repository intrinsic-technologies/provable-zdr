import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotWait
import ProvableZdr.Gate.Proof.Sub.KfFields.PendingCurrent
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine X86 X86Proofs
open CallSetup Census Census.Prov

/-- A visible completion of a carried PID-1 fork entry shows a nonzero RAX. The pending fork holds
the CPU, so only a reply completes it; a parent fork returns a negative value or a PID above 1. -/
theorem fork_complete_rax {h : List Edge} {e : Edge} {w : Cursor} (inv : Invariant installed h e.before w)
    (machines : ∀ x ∈ h, MachineInv x.before) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    {task : Task} {entry : SyscallEntry} (found : e.before.external.task? pid1 = some task)
    (carry : Coverage.Carries task.phase entry) (nr : (Engine.syscallNumber entry.context).toNat = 57)
    {ctx : ThreadContext} (vis : Control.scrubContext e.after = some ctx) : ctx.get .rax ≠ 0 := by
  obtain ⟨s, d, u, es⟩ := e
  dsimp only at *
  rcases carry with phase | ⟨wt, phase⟩ | ⟨code, phase⟩
  · have cur := KfFields.PendingCurrent.of_prefix inv machines found phase
    rcases (privconst% ProvableZdr.Gate.Proof.Sub.MTruncate.SlotWait
        ProvableZdr.Gate.Proof.Sub.MTruncate.pending_record) inv mi cur found phase step with
      ⟨c, call, who⟩ | dark
    · rcases Contracts.Attempt.call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
      · obtain rfl : d = .reply a := dec
        obtain ⟨ref, at_, eq⟩ := LinuxUserProofs.taskAt?_of_task? found
        have pend : ref.task.phase.syscallEntry?.isSome = true := by
          simp [eq, phase, Task.Phase.syscallEntry?]
        let pc : KernelData.PendingSyscall s.external pid1 := ⟨ref, cur, pend⟩
        have p : s.external.pendingSyscall? pid1 = some pc := by
          simp [pc, KernelData.pendingSyscall?, at_, cur, pend]
        obtain ⟨found', phase', _⟩ := Contracts.Attempt.ref_task pc
        rw [found] at found'
        rw [← Option.some.inj found', phase] at phase'
        have same : entry = pc.entry := Task.Phase.syscall.inj phase'
        have nr' : Engine.syscallNumber pc.entry.context = 57 :=
          BitVec.eq_of_toNat_eq (by rw [← same]; exact nr)
        obtain ⟨v, _, _, _, rec, bounds, _⟩ := Extra.ChildTrack.fork_return_state inv mi p nr' step
        obtain ⟨_, _, _, _, _, _, cres⟩ := pid1_record_entry rec rfl
        rw [scrub_callValue vis] at cres
        intro zero
        rw [zero] at cres
        have v0 : v.toInt = 0 := by simpa using cres
        omega
      · obtain ⟨_, task', entry', wait, found', blocked, _⟩ := Contracts.Attempt.call_resume dec call
        rw [who, found] at found'
        rw [← Option.some.inj found', phase] at blocked
        cases blocked
    · rw [dark] at vis; cases vis
  · exact (mi.pid1Ctx.blocked_number found phase nr).elim
  · have saved := mi.pid1Ctx.2 task found
    rw [phase] at saved
    exact saved.elim

/-- A selected PID-1 instruction leaves PID 1 visible only if it stays selected. -/
theorem own_selected {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) {ctx : ThreadContext}
    (vis : Control.scrubContext u = some ctx) : Control.selected u := by
  rcases inv.endpoint.refined.machine.control active with gate | live
  · obtain ⟨kind, _, specFn⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
    have spec := specFn inv active rfl step
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := spec
      exact (scrub_not_carries vis found (.inl phase)).elim
    | ord se np =>
      obtain ⟨row, _, _⟩ := spec
      exact ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
  · exact (LiveCryptoDF.liveCrypto_step_stack inv live active step).2.2.1

end ProvableZdr.Gate.Proof.Sub.MTruncate
