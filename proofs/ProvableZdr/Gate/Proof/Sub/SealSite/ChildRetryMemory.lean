import ProvableZdr.Gate.Proof.Sub.SealSite.ChildRetryTarget
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath KernelFrame ReporterStep

theorem privateOfTables {s u tid t b} (old : PrivateSpace s tid)
    (was : s.external.task? tid = some t) (now : u.external.task? tid = some b) (sid : b.space = t.space)
    (spaces : u.external.spaces = s.external.spaces) (fs : u.external.fileSystem = s.external.fileSystem)
    (back : u.external.backing = s.external.backing) : PrivateSpace u tid := by
  have vm {q sp} (hit : u.external.task? tid = some q) (mapped : u.external.space? q.space = some sp) :
      s.external.space? t.space = some sp := by
    cases Option.some.inj (now.symm.trans hit)
    simpa only [KernelData.space?,spaces,sid] using mapped
  refine ⟨?_,fun _ hit _ mapped => old.regions _ was _ (vm hit mapped)⟩
  intro q hit sp mapped a m pb cell page
  obtain ⟨parent,files,alloc⟩ := old.mapped _ was _ (vm hit mapped) a m pb cell page
  exact ⟨fun v found => parent v (by simpa only [KernelData.space?,spaces] using found),
    fs ▸ files,back ▸ alloc⟩

/-- Dropping the wait's retained file references preserves all task rows and memory. -/
theorem releaseTables {k u : KernelData} {files : List OpenFileId} {es} (free : VM.NoKvm k)
    (sockets : OnlyVsockSockets k) (ran : k.releaseOpenFilesChecked files = .ok (u,es)) : FileReleaseStorage k u :=
  KernelData.releaseFold_rec (FileReleaseStorage k) ⟨rfl,rfl,rfl,rfl,free,sockets⟩
    (fun v file _ prev _ e => by
      subst e
      have kept := release_file_pure v file prev.free prev.sockets
      exact ⟨kept.fs.trans prev.fs,kept.tasks.trans prev.tasks,kept.spaces.trans prev.spaces,
        kept.backing.trans prev.backing,kept.free,kept.sockets⟩)
    (KernelData.releaseOpenFilesChecked_ok ran).1

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
