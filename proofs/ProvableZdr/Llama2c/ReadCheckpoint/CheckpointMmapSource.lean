import ProvableZdr.Llama2c.ReadCheckpoint.Source
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSlot

namespace ProvableZdr.Llama2c.ReadCheckpoint
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mmap Composition

theorem checkpointMmapSource (l : Launch) {k : KernelData}
    (fs : k.fileSystem = l.initial.external.fileSystem)
    (settings : k.hostFacts.settings = l.initial.external.hostFacts.settings)
    (opened : Opened k l.ports.model) : Nonempty (Source k) := by
  obtain ⟨_,_,_,_,loaded⟩ := l.ok.loaded
  have charge := charge_of_load loaded l.ports.model
  have fee : Mmap.chargeGap? k l.ports.model = none := by
    unfold Mmap.chargeGap? KernelData.overcommit at charge ⊢
    rw [fs,settings]
    exact charge
  obtain ⟨table,entry,selected,atFd,atId⟩ := opened
  obtain ⟨md,pages,hmd,kind,tmpfs,_,_,_,_,_,_,_,_,_,_,contents,dense,_⟩ :=
    l.ok.files.regular _ _ (.inl ⟨rfl,rfl⟩)
  have len : (Spec.Llama2c.ckptBytes l.body).length = Spec.Llama2c.ckptLen := by
    have header : Spec.Llama2c.header.length = Spec.Llama2c.hdrLen := by decide +kernel
    have body : l.body.length = Spec.Llama2c.bodyLen := l.ok.bodyOk
    simp [Spec.Llama2c.ckptBytes, Spec.Llama2c.ckptLen, body, header]
  rw [len] at contents dense
  let file : FileContext k table :=
    ⟨⟨3,entry,OpenLookup.releaseFile l.ports.model,atFd,atId⟩,l.ports.model,md,rfl,fs ▸ hmd⟩
  exact ⟨⟨table,selected,file,rfl,rfl,kind,tmpfs,pages,fs ▸ contents,dense,fee⟩⟩

end ProvableZdr.Llama2c.ReadCheckpoint
