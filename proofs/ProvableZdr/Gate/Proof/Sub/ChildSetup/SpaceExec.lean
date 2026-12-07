import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecLookup
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecRead
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Pending

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs ChildExecPath ExecIsolation

/-- A committed child execve that reads the saved gate path installs inode 4. -/
theorem committed_engine {h s w tid answers r ip sp} (inv : Invariant installed h s w)
    (mi : MachineInv s) (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (address : (Engine.syscallArguments call.entry.context).arg1.toNat = pathAddress)
    (bytes : Extra.taskBytes s tid pathAddress (pathBytes ++ [0]))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .executes ip sp) :
    ∃ t, r.kernel.task? tid = some t ∧ (r.kernel.space? t.space).bind (·.executable) = some 4 := by
  obtain ⟨S,start,grow,literal⟩ := stable_of_pending mi other call address bytes
  obtain ⟨v,⟨hS,tree⟩,_,holds⟩ := exec_read mi call nr ran out
    (S := fun k => S k ∧ k.fileSystem = s.external.fileSystem) ⟨start,rfl⟩
    (fun held failed boundary => ⟨grow held.1 failed boundary,by
      unfold StackGrowth.grow
      split <;> exact held.2⟩)
  have isEngine : v.path = enginePath :=
    (literal v.kernel hS v.space v.allocation v.path holds.space holds.copied).trans (by decide : pathBytes = enginePath)
  have opened := holds.opened
  rw [isEngine] at opened
  have file4 := open_engine inv (holds.openingFiles.trans tree) opened
  obtain ⟨t,row,exe⟩ := holds.executable_file
  rw [file4] at exe
  exact ⟨t,row,exe⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
