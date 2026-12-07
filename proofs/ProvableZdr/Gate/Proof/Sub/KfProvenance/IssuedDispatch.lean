import ProvableZdr.Gate.Proof.Sub.KfProvenance.ReadAccess
import ProvableZdr.Gate.Proof.Sub.KfProvenance.StatusRead
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Stack growth and the final driver release preserve the source pipe and the
actual memory copy of a PID 1 read that returns one. -/
theorem statusCopy_dispatch {s : KernelState} {raw : RawArguments} {answers cpu r file id}
    (selected : s.external.current = some pid1)
    (opened : descriptorFile? s pid1 (raw.arg1.setWidth 32).toNat = some file)
    (target : file.target = .pipe id) (safe : VM.NoKvm s.external)
    (ran : Syscalls.execute s.external 0 raw answers cpu = .ok r) (one : r.outcome = .returns 1) :
    ∃ ctx, ctx.kernel.currentTask? = s.external.currentTask? ∧
      ctx.kernel.pipe? id = s.external.pipe? id ∧ r.kernel.tasks = s.external.tasks ∧
      StatusCopy ctx r.kernel id raw.arg2 (min raw.arg3.toNat Files.maxRwCount) := by
  have route : catalog.lookup 0 = some (fun a => growingStacks (Files.Read.execute (.decode a))) := rfl
  obtain ⟨last, body, _, _, sweep⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
  let init : Context := ⟨s.external, answers, [], none, cpu⟩
  obtain ⟨ctx, next, grows, actual, same⟩ := KernelFrame.stack_retries (ctx := init)
    (Q := fun out k => ∃ ctx next, KernelFrame.Grows s.external ctx.kernel ∧
      (Files.Read.execute (.decode raw)).run ctx = .ok (out, next) ∧ next.kernel = k)
    (fun growth action => ⟨_, _, growth, action, rfl⟩) body
  rw [one] at actual
  have source : ctx.kernel = {s.external with spaces := ctx.kernel.spaces, backing := ctx.kernel.backing} := by
    apply grows.induct_state (A := fun k => k = {s.external with spaces := k.spaces, backing := k.backing}) rfl
    intro k id start count region _ eq
    rw [eq]
    unfold StackGrowth.grow
    split <;> rfl
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at opened
  obtain ⟨task, found, table, tab, entry, slot, fileAt⟩ := opened
  let args := Files.Read.Arguments.decode raw
  let d : Files.DescriptorContext ctx.kernel table := ⟨_, entry, file, slot, by rw [source]; exact fileAt⟩
  have ftab : ctx.kernel.currentFileTable? = some table := by
    rw [source]
    change s.external.currentFileTable? = some table
    simpa [KernelData.currentFileTable?, KernelData.currentTask?, selected, found] using tab
  obtain ⟨sp, mapped, access, range⟩ := read_pipe_access args d rfl ftab target actual
  rw [status_read_handler ctx d args rfl ftab mapped target access range] at actual
  have frame := statusFrame_issued actual
  have clean : VM.NoKvm ctx.kernel := by rw [source]; exact ⟨safe.files, safe.vms⟩
  have result := sweep (same ▸ frame.noKvm clean)
  rw [result, ← same]
  refine ⟨ctx, ?_, ?_, frame.tasks.trans ?_, frame.copy⟩ <;> rw [source] <;> rfl

end ProvableZdr.Gate.Proof.Sub.KfProvenance
