import ProvableZdr.Gate.Proof.Sub.PreExec.WriteFinish

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra Extra.KernelStop Extra.ChildTrack ChildExecPath

set_option quotPrecheck false
local notation "StorageView" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.View

/-- Selecting the blocked writer installs its own address space. The byte
proved at issue remains readable for every copy attempted by this pass. -/
theorem write_pass {s : KernelState} {tid t p e file opened id} {c : Context}
    (mi : MachineInv s) (hit : s.external.task? tid = some t) (marker : MarkerWriteEntry s tid p e)
    (start : c.kernel = pipeRetryCaller s.external tid t e)
    (lookup : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id) :
    let op := Pipe.resumeWrite file [⟨(Engine.syscallArguments e.context).arg2.toNat,1⟩] 1 0
    (∀ i a n rem, op.run c ≠ .error (.input (.grewStack i a n rem))) ∧
    ∀ {out last}, op.run c = .ok (out,last) → SameMemory s.external last.kernel := by
  let buf := (Engine.syscallArguments e.context).arg2
  have initial : StorageView s.external t.space c.kernel := by
    rw [start]
    have own : (pipeRetryCaller s.external tid t e).currentTask? = some {t with phase := .syscall e} := by
      change (KernelData.setTask _ tid _).task? tid = _
      simp [task?_setTask]
    refine (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
      ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.View.mk) rfl rfl ?_ ?_ ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
    · intro b cur
      cases Option.some.inj (own.symm.trans cur)
      rfl
    · exact (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready)
        hit (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  have packet := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
    ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.one_pipe_pass)
    (base := s.external) (sid := t.space) file opened id buf false
    (fun h => (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
      ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.access_from_view) hit marker.byte h)
  obtain ⟨preserves,never⟩ := packet
  dsimp only
  unfold Pipe.resumeWrite
  rw [StateT.run_bind,held_pipe_run lookup target,Contracts.Wire.ok_bind]
  refine ⟨fun _ _ _ _ => never initial,?_⟩
  intro out last ran
  obtain ⟨spaces,backing,_⟩ := preserves initial ran
  exact ⟨spaces,backing⟩

end ProvableZdr.Gate.Proof.Sub.PreExec
