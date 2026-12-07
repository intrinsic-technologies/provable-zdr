import ProvableZdr.Gate.Proof.Machine.Fields.MasksExit
import ProvableZdr.Gate.Proof.Machine.Fields.MasksAction

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

namespace Masked
theorem read {α : Type} {act : SysM α} (reads : Reads act) : Masked act := fun h ran => reads ran ▸ h

theorem block (reason : Wait) : Masked (Syscalls.block reason) := by
  intro c last out h ran
  obtain ⟨_, tid, t, e, _, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]; apply h.set found
  exact ⟨id, (fun _ => by simp [Task.exitWork, phase]), (fun _ _ mem _ => mem)⟩

theorem wait (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) : Masked
    ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target address usage nohang) := by
  intro c last out m ran
  rw [Contracts.Attempt.doWait_def] at ran
  obtain ⟨caller, mid, readTask, tail⟩ := run_bind_ok (a := getCurrentTask) ran
  obtain ⟨rfl, _⟩ := run_getCurrentTask readTask
  have body := Transfers.run_get_bind tail
  have account (pid parent : ProcessId) (total : ResourceUsage) : Masked (setKernel
      ((mid.kernel.reapProcess pid).modifyProcess parent (fun p => {p with reapedUsage := p.reapedUsage.add total}))) := by
    rintro _ _ _ _ ⟨⟩
    apply (m.reap pid).setter
    constructor
    · exact fun _ => rfl
    · intro q
      rw [Procs.process?_modifyProcess]
      split
      · subst q; cases (mid.kernel.reapProcess pid).process? parent <;> rfl
      · rfl
  have select {α : Type} (f : α → ProcessId) (hd : α) (tl : List α) : Masked (selectChild f hd tl) :=
    read fun run => Contracts.Attempt.selectChild_keeps _ _ _ _ _ _ run
  have usageRead : Masked (LinuxUser.Syscalls.Wait4.UsageChoice.read) :=
    read fun run => Contracts.Attempt.readUsage_keeps _ _ _ run
  have status (core st) : Masked ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) core st) :=
    read fun run => (Contracts.Attempt.statusWord_spec run).1
  have bytes (addr bs full) : Masked (writeUserBytes addr bs full) := fun h run => h.memory (Procs.MemoryFrame.write run)
  have word (addr val) : Masked (writeUser32 addr val) := fun h run => h.memory (Procs.MemoryFrame.scalar (n := 4) run)
  suffices stays : Masked _ from stays m body
  repeat' first
    | with_reducible apply account
    | with_reducible apply select
    | with_reducible exact usageRead
    | with_reducible apply status
    | with_reducible apply bytes
    | with_reducible apply word
    | with_reducible apply block
    | mask_walk
end Masked

end ProvableZdr.Gate.Proof.MaskSteps
