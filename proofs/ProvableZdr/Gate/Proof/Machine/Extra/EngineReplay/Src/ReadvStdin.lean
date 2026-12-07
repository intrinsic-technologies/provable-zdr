import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadHandler
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.LiveSiteExtra
import LinuxUserProofs.Process.PipeVectorTransfer
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadPair

/-! # The engine's `readv` of the input pipe

`readv` on descriptor 0 resolves to the input pipe on both machines (`readv_pipe`) and imports
the same iovec array (`pipeImportsOfAccept`). A failed or empty import, and an import that
finds the pipe drained (the input pipe has no writer), return without touching the kernel
(`VectorQuiet`), so both machines take the same unchanged reply (`readUnchangedPair`). The copy
out of a nonempty pipe is one scatter of the queue's prefix over the imported buffers
(`scatterReplay`); the pipe layouts agree (`LiveSiteExtra.stdinLayout`, a `StdinReadLayout`), so
both queues give the same prefix and consume the same length (`readvDataTransfer`,
`readvDataReply`). Its named memory input is room in the queue and the access of each scatter
window (`WindowsOk`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection

/-- Resolve both ends of the input descriptor of a `readv`, as `readPipeFiles` does for `read`. -/
theorem readvStdinFiles {run loaded j s jt st e sf}
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_readv)
    (found : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some sf)
    (target : sf.target = .pipe soloPorts.source) (permitted : sf.Readable) :
    Nonempty (ReadPipeFd j.external (Engine.syscallArguments e.context) run.source) ∧
      Nonempty (ReadPipeFd s.external (Engine.syscallArguments e.context) soloPorts.source) := by
  let raw := Engine.syscallArguments e.context
  let fd := (raw.arg1.setWidth 32).toNat
  have used : fd ∈ ([0,1,2,3,4] : List Nat) := by
    have subset : ∀ n ∈ ([0,3,4] : List Nat), n ∈ ([0,1,2,3,4] : List Nat) := by decide
    exact subset _ (readvArguments site.toChildSyscallSite nr).1
  have both := site.targets fd used
  rw [show descriptorFile? s run.tid fd = some sf from found,Option.map_some,target] at both
  obtain ⟨jf,jfound,jtarget⟩ := Option.map_eq_some_iff.mp both
  have kind : jf.target = .pipe run.source := by simpa [jointTarget] using jtarget
  obtain ⟨a,b,rho,atJ,atS,_⟩ := site.related.ext.pages
  have jfRead : jf.Readable := by
    have h := jfound
    have q := found
    simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff] at h q
    obtain ⟨ja,atA,je,slotJ,fileJ⟩ := h
    obtain ⟨sb,atB,se,slotS,fileS⟩ := q
    have status := (site.files.agree site.joint.found site.solo.found atA atB slotJ slotS fileJ fileS).2
    simpa only [OpenFile.Readable,OpenFile.hasFlag,status] using permitted
  obtain ⟨jl⟩ := readPipeFd (raw := raw) site.joint (Option.isSome_of_eq_some atJ) jfound kind jfRead
  obtain ⟨sl⟩ := readPipeFd (raw := raw) site.solo (Option.isSome_of_eq_some atS) found target permitted
  exact ⟨⟨jl⟩,⟨sl⟩⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
