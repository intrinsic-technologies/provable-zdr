import ProvableZdr.Gate.Proof.EngineProjection.FirstWriteFinish

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FirstWrite
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop

set_option quotPrecheck false
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass
local notation "selectFailure" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteReader ProvableZdr.Gate.Proof.Extra.KernelStop.Checked.select
local notation "bindIf" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteReader ProvableZdr.Gate.Proof.Extra.KernelStop.Checked.bindIf

private theorem reader_run {c : Context} {file opened id pipe} (bs : List UserBuffer) (count : Nat)
    (live : c.kernel.pipe? id = some pipe) (reader : c.kernel.pipeHasReader id = true)
    (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false) :
    (WritePass file opened id bs count 0 true).run c =
      (withPipeWriteFailure (pipe.writeChunks count true) fun failure => do
        let acc ← walk pipe bs count (opened.hasFlag Files.OpenFlags.O_DIRECT) failure
        finish file id pipe.isEmpty count 0 acc).run c := by
  -- lean-x86: the pass reads a `WriteChoice`; `PipePass.writePass` is its copy-loop
  -- form.
  rw [show WritePass file opened id bs count 0 true =
      ProvableZdr.Gate.FrameProofs.PipePass.writePass file opened id bs count 0 true by
    rw [← ProvableZdr.Gate.FrameProofs.PipePass.writePassChoice_eq]; rfl]
  unfold ProvableZdr.Gate.FrameProofs.PipePass.writePass withPipeWriteFailure
  simp only [passTail_first _ _ _ _ _ _ _ _ blocking]
  have lookup : (ProvableZdr.Gate.FrameProofs.PipePass.pipeOf id).run c = .ok (pipe,c) := pipe_lookup_run live
  rw [StateT.run_bind,lookup,Contracts.Wire.ok_bind]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,reader,Bool.not_true,Bool.false_eq_true,ite_false]
  all_goals rfl

/-- With a reader, the first pass can return an ordinary result or save the remaining write. -/
theorem reader {c : Context} {file opened id pipe bs count tid t sp entry}
    (growth : c.failedGrowths ≠ none) (files : PipeFiles file c.kernel)
    (live : c.kernel.pipe? id = some pipe) (hasReader : c.kernel.pipeHasReader id = true)
    (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false) (current : c.kernel.current = some tid)
    (row : c.kernel.currentTask? = some t) (phase : t.phase = .syscall entry) (space : c.kernel.currentSpace? = some sp)
    (bound : count ≤ Files.maxRwCount) (backed : BackedFileMappings c.kernel t.space)
    (packet : pipe.externalReaders = 0 ∨ opened.hasFlag Files.OpenFlags.O_DIRECT = false) :
    match (WritePass file opened id bs count 0 true).run c with
    | .error why => ReadStop c.kernel c why
    | .ok (out,last) => PipeReadDone file tid t entry out last.kernel := by
  rw [reader_run bs count live hasReader blocking]
  apply selectFailure _ _ c rfl growth
  intro failure
  apply bindIf (copies pipe bs count (opened.hasFlag Files.OpenFlags.O_DIRECT) failure packet row space backed) (fun ran => bounds ran)
  intro acc info mid same active
  obtain ⟨placed,errors⟩ := info
  obtain ⟨out,last,ran,good⟩ := finish_done (c := mid) (entry := entry) id pipe.isEmpty count 0 acc
    (same ▸ files) (same ▸ current) (same ▸ row) phase (by omega) errors
  rw [ran]
  exact good

end ProvableZdr.Gate.Proof.EngineProjectionCases.FirstWrite
