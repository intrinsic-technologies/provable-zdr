import ProvableZdr.Gate.Proof.EngineProjection.CheckpointPackets

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory

/-- A missing description and an O_PATH regular description both select EBADF
after the placement parser has consumed its answer. The parser's form is a bad descriptor's
(lean-x86): it may wait, and settles a replacing mapping before unmapping. -/
theorem badCheckpointPacket {k : KernelData} {task table}
    (current : k.currentTask? = some task) (space : k.currentSpace? = some (LinuxUserProofs.Memory.space k))
    (files : k.currentFileTable? = some table) (no : NoKvm k)
    (descriptor : Option (DescriptorContext k table))
    (lookup : ∀ c : Context, (descriptorContext? k table 3).run c = pure (descriptor,c))
    (refused : ∀ d, descriptor = some d → d.openFile.hasFlag OpenFlags.O_PATH = true ∧ ∃ f, d.openFile.target = .file f)
    (answers : List Answer) (cpu : CpuInfo) : CheckpointPacket k answers cpu := by
  let c : Context := {kernel := k,answers,cpu}
  have getFd := lookup c
  have dispatch : (Mmap.execute checkpointArgs).run c = (Mmap.executeFile checkpointArgs).run c := by
    have fixed : checkpointArgs.replaces = false := rfl
    have anon : checkpointArgs.hasFlag Mmap.Arguments.MAP_ANONYMOUS = false := rfl
    have ordinary : Mmap.supported checkpointArgs = false := rfl
    have grows : Mmap.growsDownSupported checkpointArgs = false := rfl
    have fd : checkpointArgs.descriptor.toNat % 2^32 = 3 := rfl
    simp only [Mmap.execute,getCurrentTask,getFileTable,StateT.run_bind,StateT.run_get,StateT.run_pure,
      show c.kernel = k from rfl,current,files,fixed,Bool.false_and,Bool.false_eq_true,anon,Bool.not_false,
      ↓reduceIte,pure_bind,fd]
    rw [getFd]
    cases d : descriptor with
    | none => simp only [pure_bind,ordinary,grows,Bool.not_false,↓reduceIte]
    | some x =>
      obtain ⟨_,f,target⟩ := refused x d
      simp only [pure_bind,FileOperations.mmapRoute,target,ordinary,grows,Bool.not_false,↓reduceIte]
  have source : (Mmap.Source.resolve k table checkpointArgs).run c = .ok (.badDescriptor,c) := by
    unfold Mmap.Source.resolve
    rw [StateT.run_bind,show checkpointArgs.descriptor.toNat % 2^32 = 3 from rfl,getFd]
    cases d : descriptor with
    | none => rfl
    | some x => simp only [pure_bind,(refused x d).1,ite_true]; rfl
  apply checkpointPacketOf (k := k) (form := Mmap.Form.ofFile checkpointArgs true true) (fun _ => .ok (.returning Errno.EBADF.result k))
    (fun _ => ⟨_,rfl,rfl,rfl,rfl,no⟩) answers cpu
  change (Mmap.execute checkpointArgs).run c = _
  rw [dispatch]
  have supported : Mmap.fileSupported checkpointArgs = true := rfl
  have aligned : checkpointArgs.offset.toNat % BackingStore.pageSize = 0 := rfl
  simp only [Mmap.executeFile,supported,Bool.not_true,Bool.false_eq_true,↓reduceIte,getCurrentTask,getAddressSpace,
    getFileTable,StateT.run_bind,StateT.run_get,StateT.run_pure,show c.kernel = k from rfl,current,space,files,
    aligned,bne_self_eq_false,pure_bind]
  change ((Mmap.Source.resolve k table checkpointArgs).run c >>= _) = _
  rw [source]
  change ((Mmap.Choice.read (LinuxUserProofs.Memory.space k) k.placementFloor checkpointArgs
    (Mmap.Form.ofFile checkpointArgs true true)).run c >>= _) = _
  cases parsed : (Mmap.Choice.read (LinuxUserProofs.Memory.space k) k.placementFloor checkpointArgs
    (Mmap.Form.ofFile checkpointArgs true true)).run c with
  | error _ => rfl
  | ok out => obtain ⟨ch,next⟩ := out; rfl

end ProvableZdr.Gate.Proof.EngineProjectionCases
