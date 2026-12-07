import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferFrame
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteGrowth
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkReply

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.CatalogFrames ReadTail Sub.KfFields

/-- Every successful lookup of this descriptor selects the stated pipe. -/
def Selects (k : KernelData) (fd : Nat) (id : PipeId) : Prop :=
  ∀ table entry (opened : OpenFile), k.currentFileTable? = some table →
    table.descriptors.get? fd = some entry → k.openFiles.openFiles.get? entry.openFileId = some opened →
    opened.target = .pipe id

theorem Selects.reply {s u : KernelState} {answers es} {c : Call} {opened : OpenFile} {id : PipeId}
    (ref : KernelData.PendingSyscall s.external c.tid)
    (look : (Edge.mk s (.reply answers) u es).callFile c = some opened) (target : opened.target = .pipe id) :
    Selects s.external (c.args.arg1.setWidth 32).toNat id := by
  have here := (Contracts.Attempt.ref_task ref).1
  have current : s.external.currentTask? = some ref.task := by
    simp only [KernelData.currentTask?, ref.selected, Option.bind_some, here]
  intro table entry actual atTable slot row
  have held : s.external.fileTable? ref.task.fileTable = some table := by
    simpa [KernelData.currentFileTable?, current] using atTable
  have seen : (Edge.mk s (.reply answers) u es).callFile c = some actual := by
    simp only [Edge.callFile, descriptorFile?, Option.bind_eq_bind, here, held, slot, row, Option.bind_some]
  exact Option.some.inj (seen.symm.trans look) ▸ target

private theorem check_not_one {k : KernelData} {t : FileTable} (d : Files.DescriptorContext k t) (addr n : Nat) :
    Rets (fun r => ∀ v, r = .error v → v ≠ 1) (Files.checkWrite "write" d addr n) := by
  unfold Files.checkWrite
  repeat' first
    | (with_reducible refine Rets.ret ?_; rintro v eq; cases eq <;> decide)
    | with_reducible refine Rets.bind (fun _ => ?_)
    | split

/-- A scalar write reporting one fresh byte leaves the selected queue nonempty. -/
theorem scalar {ctx last : Context} {file opened id addr count}
    (ready : Files.DeliveryReady ctx.kernel) (valid : PipeBuffersValid ctx.kernel)
    (ran : (Pipe.write file opened id addr count).run ctx = .ok (.returns 1,last)) :
    pbytes last.kernel id ≠ [] := by
  unfold Pipe.write at ran
  dsimp only at ran
  split at ran
  · cases ran
  · exact (writePass_queue _ _ _ _ _ _ _ ready valid ran).filled rfl rfl

/-- Keep the target selected by the original file table through descriptor and access checks. -/
theorem write_body (args : Files.Write.Arguments) {ctx last : Context} {id : PipeId}
    (selected : Selects ctx.kernel args.descriptor.toNat id)
    (ready : Files.DeliveryReady ctx.kernel) (valid : PipeBuffersValid ctx.kernel)
    (ran : (Files.Write.execute args).run ctx = .ok (.returns 1,last)) : pbytes last.kernel id ≠ [] := by
  have start := Transfers.run_get_bind ran
  obtain ⟨table, c1, tableRun, rest⟩ := Walk.run_bind_ok start
  obtain ⟨same, tab⟩ := Transfers.run_getFileTable tableRun
  obtain ⟨space, c2, spaceRun, rest⟩ := Walk.run_bind_ok rest
  obtain ⟨maybe, c3, fdRun, rest⟩ := Walk.run_bind_ok rest
  have k3 : c3.kernel = ctx.kernel := by
    rw [ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun,
      ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun, same]
  cases maybe with
  | none => cases rest
  | some d =>
    have fd := Transfers.run_descriptorContext fdRun
    have target := selected _ _ _ tab (fd ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨ch, c4, checked, run⟩ := Walk.run_bind_ok rest
    have k4 := (Transfers.checkedWrite _ _ _ _ checked).trans k3
    cases ch with
    | error v =>
      have ne := check_not_one _ _ _ checked v rfl
      cases run
      exact (ne rfl).elim
    | ok access =>
      change (Files.FileOperations.write d space args.buffer args.count access).run c4 = _ at run
      unfold Files.FileOperations.write at run
      split at run <;> simp_all only [OpenTarget.pipe.injEq, reduceCtorEq]
      exact scalar (k4 ▸ ready) (k4 ▸ valid) run

theorem Selects.grown {k m : KernelData} {fd id} (sel : Selects k fd id) (grown : SinkRWRows.Grown k m) :
    Selects m fd id := by
  intro table entry file tab slot opened
  apply sel _ _ _ _ slot
  · simpa only [grown.openFiles] using opened
  · have tasks : m.task? = k.task? := funext fun tid => by simp [KernelData.task?, grown.tasks]
    simpa only [KernelData.currentFileTable?, KernelData.currentTask?, KernelData.fileTable?,
      tasks, grown.current, grown.fileTables] using tab

/-- Driver release and stack-growth retries preserve the result of the selected pipe write. -/
theorem reply_handler {s : KernelState} {raw answers cpu result id} (mi : MachineInv s)
    (selected : Selects s.external (raw.arg1.setWidth 32).toNat id) (valid : PipeBuffersValid s.external)
    (ran : Syscalls.execute s.external 1 raw answers cpu = .ok result) (one : result.outcome = .returns 1) :
    pbytes result.kernel id ≠ [] := by
  let post (k : KernelData) (out : Outcome) := out = .returns 1 → pbytes k id ≠ []
  apply SinkReply.dispatch_out (R := post) (rfl : catalog.lookup 1 = some _) ?_ ?_ ran one
  · intro last out run
    exact ProvableZdr.Gate.Proof.Walk.retry_exit
      (P := fun k => SinkRWRows.Grown s.external k ∧ Files.DeliveryReady k) (Q := fun out k => post k out)
      (fun _ _ _ _ _ _ h => ⟨h.1.grow .., SinkRWRows.ready_grow h.2 ..⟩)
      (fun h body observed => write_body _ (selected.grown h.1) h.2 (valid.congr h.1.pipes) (observed ▸ body))
      ⟨⟨rfl,rfl,rfl,rfl,rfl,mi.sockets⟩, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩ run
  · intro mid u out prior pipes _ reported
    rw [pbytes_congr pipes]
    exact prior reported

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
