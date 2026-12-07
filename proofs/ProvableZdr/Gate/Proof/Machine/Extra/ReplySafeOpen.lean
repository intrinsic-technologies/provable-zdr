import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeDescriptor
import ProvableZdr.Gate.Proof.Machine.Quiet.RestCalls
import LinuxUserProofs.Musl.Open.Proof
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open LinuxUser.Syscalls.Files

/-- A single unoccupied slot bounds every lowest-free reservation, including
when the process's soft descriptor limit is larger than the known slot. -/
theorem reservation_le_free {table : FileTable} {limit slot : Nat}
    (free : table.occupied slot = false) (res : Syscalls.Files.DescriptorReservation table limit 0) :
    res.descriptor ≤ slot := by
  apply Nat.le_of_not_lt
  intro lt
  have occupied := (lowestFree_spec res.lowest).2 slot lt
  rw [free] at occupied
  contradiction

theorem openCompleted_of_free
    (slot : ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
      ∀ call : KernelData.PendingSyscall s.external pid1, Engine.syscallNumber call.entry.context = 2 →
        ∃ n, n < 2 ^ 31 ∧ Pid1SlotFree s n) : Completed 2 := by
  intro h s w tid answers r inv src call pending turn nr ran ready nonrestore check
  obtain rfl := pid1_of_reply_number src.machine turn call.selected call (by rw [nr]; decide)
  obtain ⟨n, small, free⟩ := slot inv src call nr
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨v, mid, space, post, body, out, sweep, final⟩ := Files.dispatch_return
    (body := fun args => growingStacks (Open.execute (.decode args))) rfl ran
  obtain ⟨normal, selected⟩ : Errno.restartCode? v = none ∧ mid.kernel.current = some pid1 := by
    apply KernelFrame.stack_retries (Q := fun x k => Errno.restartCode? x = none ∧ k.current = some pid1) _ body
    intro c last x growth inner
    obtain ⟨rs, choice, ⟨_, read⟩, effect, value⟩ := Files.open_run_effect
      (request := (Open.Arguments.decode raw).toRequest) inner
    obtain ⟨_, t, current, _, _, _, tab, _⟩ := Files.open_resources_of_ok read
    have task : t = call.task := Option.some.inj (current.symm.trans (ReplyCopy.current_of_growth growth call))
    subst t
    have table : s.external.fileTable? call.task.fileTable = some rs.fileTable := by
      simpa only [KernelData.currentFileTable?, current, Option.bind_some, KernelData.fileTable?, growth.quiet.tables] using tab
    constructor
    · rw [value]
      apply Musl.open_effect_restart
      intro res
      exact Nat.lt_of_le_of_lt (reservation_le_free (free _ _ (pendingSyscall_lookup call).2.1 table) res) small
    · rw [effect]
      rcases QuietRest.effect_target choice with same | ⟨k, fd, target, same, _, eq⟩
      · exact same.current.trans (growth.quiet.current.trans call.selected)
      · rw [eq]
        exact same.current.trans (growth.quiet.current.trans call.selected)
  change Kvm.releaseUnheld space mid = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced src.machine body)] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  apply False.elim (check (parentReturn src call out normal (final ▸ selected) ?_))
  simpa only [KernelData.task?, (Files.open_dispatch_process_tables ran).1] using (pendingSyscall_lookup call).2.1

/-- The descriptor invariant excludes every slot at or above eight. Ledger
agreement turns the absence of an open file there into an unoccupied slot. -/
theorem eighthSlotFree {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Pid1SlotFree s 8 := by
  have agrees := Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine
  apply agrees.free
  cases held : Sub.Pid1OpenSites.pid1FdLedger h 8 with
  | none => rfl
  | some g =>
    obtain ⟨f, row, _, _⟩ := agrees.held 8 g held
    rw [src.machine.fds.1.2.2.2.2.2.2.2.2 8 (by decide)] at row
    cases row

theorem openCompleted : Completed 2 :=
  openCompleted_of_free fun inv src _ _ => ⟨8, by decide, eighthSlotFree inv src⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
