import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteFinish

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A sequence of read-only operations may stop quietly or reach its completion
with the selected task and the reference needed for the release sweep. -/
private def Checked (k : KernelData) (post : Outcome → KernelData → Prop) (op : SysM Outcome) : Prop :=
  ∀ c, c.kernel = k → c.failedGrowths ≠ none → match op.run c with
    | .error why => ReadStop k c why
    | .ok (out,last) => post out last.kernel

private theorem Checked.bindIf {α k post} {a : SysM α} {f : α → SysM Outcome} {good : α → Prop}
    (first : ReadStep k a) (value : Procs.Retry.Write.Produces a good)
    (rest : ∀ x, good x → Checked k post (f x)) : Checked k post (a >>= f) := by
  intro c same activeGrowth
  have h := first c same activeGrowth
  rw [StateT.run_bind]
  cases ran : a.run c with
  | error why => simpa only [ran,Bind.bind,Except.bind] using h
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [ran] at h
    have after := rest x (value ran) mid h.kernel h.activeGrowth
    dsimp only [Bind.bind,Except.bind]
    cases final : (f x).run mid with
    | error why =>
      rw [final] at after
      exact ⟨after.toCopyStop,fun sid start n left eq =>
        List.length_pos_iff.mp (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (after.packet _ _ _ _ eq)) h.length)⟩
    | ok pair => simpa only [final] using after

private theorem Checked.bind {α k post} {a : SysM α} {f : α → SysM Outcome}
    (first : ReadStep k a) (rest : ∀ x, Checked k post (f x)) : Checked k post (a >>= f) :=
  Checked.bindIf (good := fun _ => True) first (fun _ => True.intro) (fun x _ => rest x)

/-- lean-x86: a write pass reads its copy outcome (`Pipe.WriteChoice.read`) before its chunk loop.
It peeks at most two answers and consumes up to three, and changes nothing else. -/
private theorem writeChoice (k : KernelData) (n : Nat) : ReadStep k (Pipe.WriteChoice.read n) := by
  have peek := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.GatherStop
    ProvableZdr.Gate.Proof.Extra.KernelStop.ReadStep.peek) k
  have answer := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.GatherStop
    ProvableZdr.Gate.Proof.Extra.KernelStop.ReadStep.answer) k
  have dropped := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.GatherStop
    ProvableZdr.Gate.Proof.Extra.KernelStop.ReadStep.discard) answer
  unfold Pipe.WriteChoice.read
  repeat' (try dsimp only) <;> first
    | with_reducible exact peek _
    | with_reducible exact dropped
    | with_reducible apply ReadStep.of_pure
    | with_reducible apply ReadStep.of_invalid
    | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
    | split

private theorem Checked.select {k post} (chunks : List Nat) {f : Option (Nat × Errno × Nat) → SysM Outcome}
    (rest : ∀ failure, Checked k post (f failure)) : Checked k post (withPipeWriteFailure chunks f) := by
  unfold withPipeWriteFailure
  exact Checked.bind (writeChoice k chunks.length) (fun _ => rest _)

/-- A write retry with a reader has no kernel-level failure beyond a checked
user copy or a rejected input. It returns an ordinary value or installs a wait. -/
theorem pipe_write_reader {c : Context} {file opened id pipe bs count written tid t sp entry}
    (growth : c.failedGrowths ≠ none) (files : PipeFiles file c.kernel)
    (fileRow : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (live : c.kernel.pipe? id = some pipe) (reader : c.kernel.pipeHasReader id = true)
    (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false) (current : c.kernel.current = some tid)
    (row : c.kernel.currentTask? = some t) (phase : t.phase = .syscall entry) (space : c.kernel.currentSpace? = some sp)
    (ranges : copyRanges c.kernel t .read bs written count)
    (packet : pipe.externalReaders = 0 ∨ opened.hasFlag Files.OpenFlags.O_DIRECT = false) :
    match (Pipe.resumeWrite file bs count written).run c with
    | .error why => ReadStop c.kernel c why
    | .ok (out,last) => PipeReadDone file tid t entry out last.kernel := by
  rw [pipe_retry_reader_run bs count written fileRow target live reader blocking]
  apply Checked.select _ _ c rfl growth
  intro failure
  apply Checked.bindIf (pipe_write_copies pipe (opened.hasFlag Files.OpenFlags.O_DIRECT) failure packet row space ranges)
    (fun ran => pipe_write_chunk_result ran)
  intro acc info mid same activeGrowth
  have bound := ranges.1
  obtain ⟨placed,errors⟩ := info
  obtain ⟨out,last,ran,done_⟩ := pipe_write_finish (c := mid) (entry := entry) id pipe.isEmpty count written acc
    (same ▸ files) (same ▸ current) (same ▸ row) phase (by omega) errors
  rw [ran]
  exact done_

end ProvableZdr.Gate.Proof.Extra.KernelStop
