import ProvableZdr.Gate.Proof.EngineProjection.CheckpointOutcome
import ProvableZdr.Gate.Proof.EngineProjection.CheckpointDecode

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory

/-- A checkpoint mapping's parsed choice for the form its descriptor gives (lean-x86:
`Mmap.Source.waits` and `preUnmapRefused` enter the form). -/
abbrev CheckpointChoice (k : KernelData) (form : Mmap.Form) :=
  Mmap.Choice (LinuxUserProofs.Memory.space k) k.placementFloor checkpointArgs form

/-- The checkpoint handler either rejects its answers or returns an ordinary
value with the pending task and the driver's release preconditions intact. -/
def CheckpointPacket (k : KernelData) (answers : List Answer) (cpu : CpuInfo) : Prop :=
  let run := (Mmap.execute checkpointArgs).run {kernel := k,answers,cpu}
  (∃ err, run = .error (.input err)) ∨
    ∃ (value : BitVec 64) (u : KernelData) (rest : List Answer),
      run = .ok (value,{kernel := u,answers := rest,cpu}) ∧ Errno.restartCode? value = none ∧
      u.current = k.current ∧ u.tasks = k.tasks ∧ NoKvm u

theorem checkpointPacketOf {k : KernelData} {form : Mmap.Form}
    (effect : CheckpointChoice k form → Except Stop Syscalls.Effect)
    (total : ∀ choice, ∃ eff, effect choice = .ok eff ∧ Errno.restartCode? eff.value = none ∧
      eff.kernel.current = k.current ∧ eff.kernel.tasks = k.tasks ∧ NoKvm eff.kernel)
    (answers : List Answer) (cpu : CpuInfo)
    (handler : let c : Context := {kernel := k,answers,cpu}
      (Mmap.execute checkpointArgs).run c = (do
        let (choice,next) ← (Mmap.Choice.read (LinuxUserProofs.Memory.space k) k.placementFloor
          checkpointArgs form).run c
        let eff ← effect choice
        return (eff.value,{next with kernel := eff.kernel}))) : CheckpointPacket k answers cpu := by
  dsimp only [CheckpointPacket]
  rcases decodeNonreplacing k checkpointArgs _ rfl answers cpu with ⟨err,refused⟩ | ⟨choice,rest,packet⟩
  · exact .inl ⟨err,by rw [handler,refused]; rfl⟩
  · obtain ⟨eff,selected,normal,cur,tasks,no⟩ := total choice
    refine .inr ⟨eff.value,eff.kernel,rest,?_,normal,cur,tasks,no⟩
    rw [handler,packet,ProvableZdr.Gate.Proof.EngineProjectionCases.mmapReadAnswers]
    simp only [bind,Except.bind,selected]; rfl

theorem regularCheckpointPacket {k file} (site : MmapRegularSite k checkpointArgs file) (no : NoKvm k)
    (charge : Mmap.chargeGap? k file = none) (nowait : site.source.waits = false) (answers : List Answer) (cpu : CpuInfo) :
    CheckpointPacket k answers cpu :=
  checkpointPacketOf site.choiceEffect (checkpointEffect site no charge nowait) answers cpu (site.run rfl rfl rfl answers cpu)

end ProvableZdr.Gate.Proof.EngineProjectionCases
