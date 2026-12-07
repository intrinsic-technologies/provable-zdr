import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteRegularPass
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteInode
import LinuxUserProofs.VM.WriteFile
import ProvableZdr.Gate.LinuxLemmas.Read

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files
open ProvableZdr.Gate.Contracts.Wire (ok_bind)

/-- lean-x86: a write first asks whether the file is immutable. On tmpfs the check reads
at most one reply and refuses or stops on an invalid one. -/
private theorem immutableStep (k : KernelData) (md : FileMetadata) (tmpfs : md.fileSystemType = some .tmpfs) :
    ReadStep k (immutableRefusal? "write" md) := by
  have next := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer) k
  have state : ReadStep k (get : SysM Context) := fun _ same active => ⟨same,active,Nat.le_refl _⟩
  have peek : ReadStep k (peekAnswer? : SysM (Option Answer)) := by
    unfold peekAnswer?; exact ReadStep.of_bind state (fun _ => ReadStep.of_pure _ _)
  have err (e : Errno) : ReadStep k (WriteError.read e) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteRegularPass
      ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.errorAnswer) k e
  obtain ⟨impl,found⟩ : ∃ i, implementationOf md = some i := by
    rw [show implementationOf md = FileSystemType.tmpfs.properties.implementation by
      simp only [implementationOf,tmpfs,Option.bind_some]]
    exact ⟨_,rfl⟩
  unfold immutableRefusal?
  simp only [found]
  repeat' (try dsimp only) <;> first
    | with_reducible apply ReadStep.of_pure
    | with_reducible apply ReadStep.of_invalid
    | with_reducible refine ReadStep.of_bind (ReadStep.of_invalid _) (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind peek (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind next (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind (err _) (fun _ => ?_)
    | split

theorem scalarFileWrite {c : Context} {t tab sp p lim n ps} (f : FileContext c.kernel tab) (b count : BitVec 64)
    (kind : f.metadata.kind = .regular) (ordinary : reachesDevtmpfsFile f.metadata = false)
    (tmpfs : f.metadata.fileSystemType = some .tmpfs)
    (seals : ∀ sz pos n, sealRefuses f.metadata.seals sz pos n = false)
    (contents : c.kernel.fileSystem.contents.get? f.file = some (.known n ps))
    (mapped : c.kernel.hostFacts.fileIdentitiesMapped = .known true)
    (proc : c.kernel.currentProcess? = some p) (limit : p.limits.get? RLIMIT_FSIZE = some lim)
    (row : c.kernel.currentTask? = some t) (parent : t.space = ⟨0⟩)
    (space : c.kernel.currentSpace? = some sp) (regions : ParentRegions c.kernel)
    (clean : VM.NoKvm c.kernel) (active : c.failedGrowths ≠ none)
    (signal : ∀ ctx : Context, ctx.kernel = c.kernel → SendSignal.sendFileSizeSignal.run ctx = .ok ((),ctx)) :
    AttemptResult c ((Write.executeFile f.toDescriptorContext sp b count).run c) := by
  have found := VM.fileContext_selected f
  have notDevice : f.metadata.kind.specialDevice?.isSome = false := by rw [kind]; rfl
  have present : c.kernel.space? ⟨0⟩ = some sp := by
    simpa only [KernelData.currentSpace?,row,Option.bind_some,parent] using space
  have taskAt (d : Context) (same : d.kernel = c.kernel) : getCurrentTask.run d = .ok (t,d) := by
    simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,same,row]; rfl
  have limitAt (d : Context) (same : d.kernel = c.kernel) : (resourceLimit RLIMIT_FSIZE).run d = .ok (lim,d) :=
    VM.resourceLimit_run d.kernel d.answers d.events p lim (by rw [same]; exact proc) limit
  unfold Write.executeFile
  simp only [found,gapOnDeviceNodeOrDevtmpfsFile,notDevice,ordinary,Bool.false_eq_true,↓reduceIte,pure_bind]
  cases writable : f.openFile.writable? with
  | none => exact ⟨t,row,clean⟩
  | some canWrite =>
    cases usable : transferRange? f.openFile.offset count.toNat with
    | none => exact ⟨t,row,clean⟩
    | some range =>
      let file : Write.FileTarget.Context c.kernel tab :=
        {f with space := sp, buffer := b.toNat, request := count.toNat,limit := lim, credentials := t.credentials, writable := canWrite.down, rangeValid := range.down}
      let known : WriteKnownContext c.kernel file.toTransfer := ⟨n,ps,kind,contents⟩
      have choose := (privconst% LinuxUserProofs.VM.WriteFile LinuxUserProofs.VM.writeKnown_selected) known
      dsimp only
      -- lean-x86: a tmpfs file passes the `O_DIRECT` guard (`LinuxLemmas.Read`); then the
      -- immutable-file check reads at most one reply.
      simp only [kind,reduceBEq,Bool.false_eq_true,↓reduceIte,
        LinuxLemmas.gapOnDirectTransfer_pass "write" f (LinuxLemmas.directGuard_of_tmpfs _ tmpfs),pure_bind]
      refine (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteRegularPass
        ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.before) (immutableStep c.kernel f.metadata tmpfs)
        (fun r => ?_) c rfl active
      intro d same active'
      cases r with
      | some result => exact ⟨t,by rw [same]; exact row,by rw [same]; exact clean⟩
      | none =>
        dsimp only
        simp only [StateT.run_bind,limitAt d same,taskAt d same,ok_bind]
        dsimp only [file] at choose
        rw [choose]
        exact regularWritePass file known mapped seals regions present row parent clean signal d same active'

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
