import ProvableZdr.Gate.Proof.Machine.ProcessReleaseFile
import ProvableZdr.Gate.Proof.Machine.ProcessResourceTables

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The driver sweep after a returning syscall keeps the final handler state when it
has no KVM objects. The body can use premises specific to its original kernel. -/
theorem Handles.returningAt {child k nr raw answers cpu r body}
    (which : catalog.lookup nr = some (Handler.returning body))
    (keep : ∀ {v last}, (body raw).run ⟨k, answers, [], none, cpu⟩ = .ok (v, last) →
      HandlerState child last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : HandlerResult child r.outcome r.kernel := by
  obtain ⟨v, last, space, post, op, out, sweep, eq⟩ := Files.dispatch_return which ran
  have held := keep op
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ held.noKvm.allKvmReferenced] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [eq, out]
  exact .returned _ held

/-- Removing or replacing a descriptor preserves the table itself. Each final
release preserves the descriptions that blocked pipe calls still reference. -/
theorem descriptor_completed {s u : KernelState} {tid nr raw answers r es child}
    (mi : MachineInv s) (old : Facts s.external child) (number : nr = 3 ∨ nr = 33)
    (ran : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have h := HandlerState.of_machine mi old
  apply HandlerResult.complete _ done_
  rcases number with rfl | rfl
  · apply Handles.returningAt (body := fun raw => Close.execute (Close.Arguments.decode raw)) rfl _ ran
    intro v last op
    rcases Files.close_run_release _ op with same | ⟨table, fd, file, events, released⟩
    · rw [same]; exact h
    · exact (h.modifyFileTable table (·.erase fd)).releaseChecked mi.sockets released
  · apply Handles.returningAt (body := fun raw => Dup2.execute (Dup2.Arguments.decode raw)) rfl _ ran
    intro v last op
    rcases Installs.dup2_run _ op with same | ⟨_, caller, d, _, _, _, placed | ⟨file, es, released⟩⟩
    · rw [same]; exact h
    · rw [placed]; exact h.modifyFileTable _ _
    · exact (h.modifyFileTable caller.fileTable _).releaseChecked mi.sockets released

end ProvableZdr.Gate.Proof.Procs
