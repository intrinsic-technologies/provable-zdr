import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterStdout
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.WritePipes
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkReply
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields

/-- A scalar write to the status pipe preserves another pipe through the user
buffer checks, any stack growth retry, and the final driver release. -/
theorem reporterWrite_other {s : KernelState} {tid : Tid} {raw : RawArguments}
    {status other : PipeId} {r answers cpu} (mi : MachineInv s)
    (current : s.external.current = some tid)
    (file : descriptorFile? s tid (raw.arg1.setWidth 32).toNat = some (Llama2c.pipeFile status 1))
    (reader : s.external.pipeHasReader status = true) (ne : other ≠ status)
    (ran : Syscalls.execute s.external 1 raw answers cpu = .ok r) :
    SinkDispatch.KeepB other s.external r.kernel := by
  apply SinkDispatch.dispatch_keep (rfl : catalog.lookup 1 = some _) _ ran
  intro last out run
  apply ProvableZdr.Gate.Proof.Walk.retry_exit (P := SinkRWRows.Grown s.external)
    (Q := fun _ k => SinkDispatch.KeepB other s.external k)
    (fun _ _ _ _ _ _ h => h.grow ..) _ ⟨rfl,rfl,rfl,rfl,rfl,mi.sockets⟩ run
  intro ctx last out grown body
  change (Files.Write.execute (Files.Write.Arguments.decode raw)).run ctx = .ok (out,last) at body
  obtain ⟨table,c1,tables,rest⟩ := Quiet.Handlers.Walk.run_bind_ok (Transfers.run_get_bind body)
  obtain ⟨same,found⟩ := Transfers.run_getFileTable tables
  obtain ⟨space,c2,spaces,rest⟩ := Quiet.Handlers.Walk.run_bind_ok rest
  obtain ⟨maybe,c3,lookup,rest⟩ := Quiet.Handlers.Walk.run_bind_ok rest
  have same3 : c3.kernel = ctx.kernel := (Walk.Reads.descriptor _ _ _ lookup).trans
    ((Walk.Reads.space spaces).trans (congrArg Context.kernel same))
  apply SinkRWRows.keepB_congr grown.pipes
  cases maybe with
  | none => cases rest; exact SinkDispatch.KeepB.of_eq (congrArg KernelData.pipes same3)
  | some d =>
    have fd := Transfers.run_descriptorContext lookup
    have tasks : ctx.kernel.task? = s.external.task? := funext fun t => by
      simp only [KernelData.task?,grown.tasks]
    have tableAt : s.external.currentFileTable? = some table := by
      simpa only [KernelData.currentFileTable?, KernelData.currentTask?, tasks,
        KernelData.fileTable?, grown.tasks, grown.current, grown.fileTables] using found
    have selected : s.external.task? tid >>= (fun t => s.external.fileTable? t.fileTable) = some table := by
      simpa only [KernelData.currentFileTable?, KernelData.currentTask?, current, Option.bind_some,
        Option.bind_eq_bind] using tableAt
    obtain ⟨task,taskAt,tab⟩ := Option.bind_eq_some_iff.mp selected
    have atFd := d.descriptorPresent
    rw [fd] at atFd
    change table.descriptors.get? (raw.arg1.setWidth 32).toNat = some d.entry at atFd
    have actual : d.openFile = Llama2c.pipeFile status 1 := by
      have opened := d.openFilePresent
      rw [grown.openFiles] at opened
      simpa only [descriptorFile?, taskAt, Option.bind_eq_bind, Option.bind_some, tab, atFd,
        opened, Option.some.injEq] using file
    obtain ⟨ch,c4,check,run⟩ := Quiet.Handlers.Walk.run_bind_ok rest
    have same4 := (Transfers.checkedWrite _ _ _ _ check).trans same3
    cases ch with
    | error err => cases run; exact SinkDispatch.KeepB.of_eq (congrArg KernelData.pipes same4)
    | ok access =>
      change (Files.FileOperations.write d space _ _ access).run c4 = _ at run
      have target : d.openFile.target = .pipe status := by rw [actual]; rfl
      unfold Files.FileOperations.write at run
      split at run <;> rename_i ht <;> rw [target] at ht <;> try (cases ht; done)
      cases ht
      have live : c4.kernel.pipeHasReader status = true := by
        simpa only [same4,KernelData.pipeHasReader,grown.openFiles,KernelData.pipe?,grown.pipes] using reader
      have kept := Pid1OpenSites.Marker.write_others (origin := ctx.kernel) _ _ _ _
        (fun _ _ => by rw [same4]) live run
      exact .inl (SinkRead.bytesOf_of_pipe (kept other ne))

end ProvableZdr.Gate.Proof.Sub.ChildExec
