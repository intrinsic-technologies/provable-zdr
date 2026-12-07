import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.CopyFrame
import ProvableZdr.Gate.Proof.Sub.MTruncate.WriteSignal
import ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

/-- Synchronization only runs for known contents. At a model write no address
space maps those pages, including after a retry that extended a stack. -/
def WriteUnmapped (k : KernelData) : Prop :=
  ∀ size pages, k.fileSystem.contents.get? 7 = some (.known size pages) → VM.NoFileMappings k 7

theorem WriteUnmapped.grows {k u} (safe : WriteUnmapped k) (growth : KernelFrame.Grows k u)
    (tree : u.fileSystem = k.fileSystem) : WriteUnmapped u := by
  intro size pages known
  have old := safe size pages (tree ▸ known)
  rintro ⟨sid,sp⟩ row pair inside pg tag
  apply Fields.File7.grows_omits growth (sid := sid) _ sp
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp row) pair inside pg tag
  intro before found
  exact old (sid,before) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

private theorem writeStorage {k : KernelData} (safe : WriteUnmapped k) (pos : Nat) (bytes : List UInt8) :
    ∃ backing tree, k.writeFile 7 pos bytes = {k with backing := backing,fileSystem := tree} := by
  unfold KernelData.writeFile
  split
  · exact ⟨_,_,rfl⟩
  · cases h : k.fileSystem.contents.get? 7 with
    | none => exact ⟨_,_,rfl⟩
    | some c =>
      cases c with
      | unknown => exact ⟨_,_,rfl⟩
      | known sz pages =>
        dsimp only
        exact ⟨_,_,VM.syncFile_of_unmapped _ 7 (safe sz pages h)⟩

private theorem stripFrame (k : KernelData) (cred : Credentials) :
    TransferFrame k (k.removeFilePrivileges 7 cred) := ⟨IoRows.same,TransferObjects.same⟩

private theorem effectFrame {k : KernelData} {table} (safe : WriteUnmapped k) (free : VM.NoKvm k)
    (ctx : Write.FileTarget.Context k table) (file : ctx.file = 7)
    (choice : Write.FileTarget.Choice k ctx) :
    let u := (Write.effect k (.file ctx) choice).kernel
    TransferFrame k u ∧ VM.NoKvm u := by
  have regular := ctx.targetIsFile.trans (congrArg OpenTarget.file file)
  have strip (cred : Credentials) : TransferFrame k (k.removeFilePrivileges ctx.file cred) ∧
      VM.NoKvm (k.removeFilePrivileges ctx.file cred) := file ▸ ⟨stripFrame _ _,⟨free.files,free.vms⟩⟩
  have transfer (pos : Nat) (bytes : List UInt8) (cred : Credentials) :
      let u := (k.writeFile ctx.file pos bytes).removeFilePrivileges ctx.file cred
      TransferFrame k u ∧ VM.NoKvm u ∧ u.openFiles = k.openFiles := by
    rw [file]
    obtain ⟨back,tree,eq⟩ := writeStorage safe pos bytes
    rw [eq]
    exact ⟨⟨IoRows.same,TransferObjects.same⟩,⟨free.files,free.vms⟩,rfl⟩
  have offset (pos : Nat) (bytes : List UInt8) (cred : Credentials) (n : Nat) :
      let u := (k.writeFile ctx.file pos bytes).removeFilePrivileges ctx.file cred
      TransferFrame k (u.setOpenFileOffset ctx.entry.openFileId ctx.openFile n) ∧
        VM.NoKvm (u.setOpenFileOffset ctx.entry.openFileId ctx.openFile n) := by
    obtain ⟨prior,clean,files⟩ := transfer pos bytes cred
    exact ⟨prior.trans (TransferFrame.offset (files ▸ ctx.openFilePresent) n),
      VM.noKvm_setOpenFileOffset clean _ _ _ (by intro obj; rw [regular]; exact nofun)⟩
  cases choice with
  | failedBeforeTransfer failure =>
    simp only [Write.effect,Files.file_write_eq]
    split <;> first | exact ⟨.refl _,free⟩ | exact strip _
  | transferred success =>
    simp only [Write.effect,Files.file_write_eq]
    split <;> first | exact ⟨.refl _,free⟩ | exact offset _ _ _ _
  | stoppedDuringTransfer stopped =>
    simp only [Write.effect,Files.file_write_eq]
    split
    · exact ⟨(transfer _ _ _).1,(transfer _ _ _).2.1⟩
    · exact offset _ _ _ _

/-- A completed regular-file body preserves its transfer frame even on a
file-size refusal or a partially completed write. -/
theorem modelWriteBody {f : OpenFile} {c last : Context} {out} (a : Write.Arguments)
    (safe : WriteUnmapped c.kernel) (free : VM.NoKvm c.kernel) (target : f.target = .file 7)
    (desc : Files.WriteDescription c.kernel a.descriptor.toNat f)
    (drops : ∀ ref : Context, Files.writeSignalView ref.kernel = Files.writeSignalView c.kernel →
      SendSignal.sendFileSizeSignal ref = .ok ((),ref))
    (ran : (Write.execute a).run c = .ok (out,last)) :
    ∃ v, out = .returns v ∧ TransferFrame c.kernel last.kernel ∧ VM.NoKvm last.kernel := by
  let R := fun u => Files.writeSignalView u = Files.writeSignalView c.kernel ∧ TransferFrame c.kernel u ∧ VM.NoKvm u
  have signal : Files.WriteActions.KernelKeeps R SendSignal.sendFileSizeSignal := by
    intro before after v prior ok
    rw [show SendSignal.sendFileSizeSignal.run before = .ok ((),before) from drops before prior.1] at ok
    cases ok; exact prior
  obtain ⟨v,tag,_,kept⟩ := Files.WriteActions.descriptor_kernel_result (pre := R) (post := fun _ => R)
    a (fun _ _ h => h) (fun table present d number => by
      have named : d.openFile.target = .file 7 := desc table present d number ▸ target
      refine ⟨⟨_,named⟩,fun space => ?_⟩
      have model (fc : FileContext c.kernel table) (hit : fileContext? c.kernel d = some fc) : fc.file = 7 :=
        OpenTarget.file.inj (fc.targetIsFile.symm.trans ((congrArg DescriptorContext.openFile (Files.context_description hit)) ▸ named))
      apply Files.WriteActions.file_kernel_result d space a.buffer a.count signal (fun _ _ h => h)
      · intro fc hit cred
        rw [model fc hit]
        exact ⟨rfl,stripFrame _ _,⟨free.files,free.vms⟩⟩
      · intro ctx hit count choice
        exact ⟨Files.weights_effect_signal_view ctx choice,effectFrame safe free ctx (model _ hit) choice⟩)
    ⟨rfl,.refl _,free⟩ ran
  exact ⟨v,tag,kept⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
