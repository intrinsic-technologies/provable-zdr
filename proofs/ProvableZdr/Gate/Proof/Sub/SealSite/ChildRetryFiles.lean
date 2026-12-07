import ProvableZdr.Gate.Proof.Sub.SealSite.ChildWritePages
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteSource

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.RetryFiles
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra Extra.ChildTrack Sub.PhaseWindows KernelFrame

private def Kept (base k : KernelData) : Prop := PageStep base k ∧ k.fileSystem = base.fileSystem

private instance (base : KernelData) : ExactWalk.BodyCore (Kept base) where
  tables h tasks spaces fs backing host procs opened cur :=
    ⟨ExactWalk.BodyCore.tables h.1 tasks spaces fs backing host procs opened cur,fs.trans h.2⟩
  task h row owned space proc sel := ⟨ExactWalk.BodyCore.task h.1 row owned space proc sel,h.2⟩
  stores h edit := ⟨ExactWalk.BodyCore.stores h.1 edit,by cases Procs.MemoryFrame.of_stores edit; exact h.2⟩
  queue id info h := ⟨ExactWalk.BodyCore.queue id info h.1,h.2⟩
  fatal {k} pid proc status h ne row ready := by
    have fs := congrArg KernelData.fileSystem (Stored.groupExit k pid proc status (k.threadsInOrder pid)).fields
    exact ⟨ExactWalk.BodyCore.fatal pid proc status h.1 ne row ready,fs.trans h.2⟩

/-- A pipe retry changes the pipe or signal state; the filesystem, socket protocols and
the surviving task's address-space identity persist. -/
theorem body {s : KernelState} {tid t e file buf c out last} (was : s.external.task? tid = some t) (mi : MachineInv s)
    (active : c.kernel = Extra.KernelStop.pipeRetryCaller s.external tid t e)
    (ran : (Pipe.resumeWrite file [⟨buf,1⟩] 1 0).run c = .ok (out,last)) :
    last.kernel.fileSystem = s.external.fileSystem ∧ OnlyVsockSockets last.kernel ∧
      (∀ b, last.kernel.task? tid = some b → b.space = t.space) := by
  have init : ExactWalk.State (Kept s.external) c.kernel := by
    rw [active]
    have pg : PageStep s.external (Extra.KernelStop.pipeRetryCaller s.external tid t e) :=
      (PageStep.current _ (some tid)).trans (.setTask _ tid _ was rfl)
    exact ⟨⟨pg,rfl⟩,(privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) was
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions),⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩,mi.sockets⟩
  have after_ := (privconst% ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactWalk
    ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactWalk.resumeWrite) (F := Kept s.external) file [⟨buf,1⟩] 1 0 init ran
  refine ⟨after_.1.2,after_.2.2.2,?_⟩
  intro b hit
  obtain ⟨prior,found,same⟩ := (after_.1.1 mi.peerPages.2).tasks _ _ hit
  cases Option.some.inj (was.symm.trans found)
  exact same.symm

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.RetryFiles
