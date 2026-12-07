import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Cases
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeBodies
import ProvableZdr.Gate.Proof.Machine.CallPolicyFiles

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem engine_pipe_fd {s : KernelState} {tid} (mi : MachineInv s)
    (child : tid ≠ pid1) (engine : childExecutable s tid = some 4)
    (call : KernelData.PendingSyscall s.external tid)
    (writes : (Engine.syscallNumber call.entry.context).toNat = 1 ∨
      (Engine.syscallNumber call.entry.context).toNat = 20) :
    PipeFd ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat s.external := by
  intro table entry f ft row opened
  let raw := Engine.syscallArguments call.entry.context
  have actual : Quiet.rawFile? s.external raw = some f := by
    simp only [Quiet.rawFile?, ft, Option.bind_eq_bind, Option.bind_some, raw, row, opened]
  rw [Quiet.rawFile_eq call.selected] at actual
  let c : Call := ⟨tid,(Engine.syscallNumber call.entry.context).toNat,raw,none⟩
  apply CallPolicy.engineWriteTarget (c := c) (mi.childCalls.engine.pending tid child call engine).1.args writes
  exact mi.childFds.engine _ _ _ child engine actual

/-- PID 1 and the pre-exec child have no writev syscall site. -/
theorem engine_of_writev {s : KernelState} {tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : (Engine.syscallNumber call.entry.context).toNat = 20) :
    tid ≠ pid1 ∧ childExecutable s tid = some 4 := by
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    obtain ⟨pc,_,_,row,_⟩ := Coverage.pid1SiteNumbers_of_ctx mi.pid1Ctx _ _ found phase 20 number
    exact ((by decide +kernel : ∀ p ∈ Coverage.syscallRows, p.2 ≠ 20) _ row rfl)
  refine ⟨child,?_⟩
  apply Classical.byContradiction
  intro other
  have allowed := (mi.childCalls.gate.pending tid child call other).allowed
  rw [number] at allowed
  exact (by decide : 20 ∉ childGateNumbers) allowed

/-- An engine writev that resolves a description can only select one of its two standard pipe writers. -/
theorem writevFileSystem : ForNumber 20 FileSystemAway := by
  intro h s w tid answers r call inv mi sites pending number ran
  have nr : Engine.syscallNumber call.entry.context = 20 := BitVec.eq_of_toNat_eq number
  rw [nr] at ran
  obtain ⟨child,engine⟩ := engine_of_writev mi call number
  have tree := writev_pipe_dispatch (engine_pipe_fd mi child engine call (.inr number)) inv.endpoint.noKvm ran
  intro ino away
  rw [tree]
  exact ⟨rfl,rfl⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
