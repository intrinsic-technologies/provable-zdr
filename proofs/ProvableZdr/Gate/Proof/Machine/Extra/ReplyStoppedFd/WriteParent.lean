import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteTargets
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteSlots

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files

theorem writePipeAttempt {h s tid t entry c tab sp id pipe} (src : SourceFacts h s)
    (growth : KernelFrame.Grows s.external c.kernel) (on : s.external.current = some tid)
    (atTask : s.external.task? tid = some t) (phase : t.phase = .syscall entry)
    (row : c.kernel.currentTask? = some t) (space : c.kernel.currentSpace? = some sp)
    (d : DescriptorContext c.kernel tab) (b n : BitVec 64)
    (kind : d.openFile.target = .pipe id) (live : c.kernel.pipe? id = some pipe)
    (range : ∀ a len, c.kernel.pastEndStop? t.space .read a len = none)
    (clean : VM.NoKvm c.kernel) (active : c.failedGrowths ≠ none) :
    AttemptResult c ((checkedWrite d sp b n).run c) := by
  apply checkedWritePipe d b n row clean kind
  cases reader : c.kernel.pipeHasReader id with
  | false => exact scalarPipeWriteClosed c b n src growth rfl on atTask phase live reader clean active
  | true =>
    have selected : c.kernel.current = some tid := by rw [CopyGrowth.kernel_after_growth growth]; exact on
    exact scalarPipeWriteWithReader b n active live reader selected row phase space clean
      ⟨by simpa only [Nat.zero_add] using Nat.min_le_right n.toNat maxRwCount,fun _ _ _ _ _ => range _ _⟩
      (.inl (src.extra.pipesInside.growth growth id pipe live))

theorem parentWriteMethod {h s w t entry c tab sp}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (growth : KernelFrame.Grows s.external c.kernel) (on : s.external.current = some pid1)
    (atTask : s.external.task? pid1 = some t) (phase : t.phase = .syscall entry)
    (row : c.kernel.currentTask? = some t) (space : c.kernel.currentSpace? = some sp)
    (table : c.kernel.currentFileTable? = some tab) (d : DescriptorContext c.kernel tab)
    (b n : BitVec 64) (clean : VM.NoKvm c.kernel) (active : c.failedGrowths ≠ none) :
    AttemptResult c ((checkedWrite d sp b n).run c) := by
  have fields := CopyGrowth.kernel_after_growth growth
  have selected : c.kernel.current = some pid1 := by rw [fields]; exact on
  have facts : Pid1ProcessFacts c.kernel := by
    rw [fields]
    exact ⟨inv.endpoint.pid1Process.rootNamespace,inv.endpoint.pid1Process.reaper,
      inv.endpoint.pid1Process.task,inv.endpoint.pid1Process.group⟩
  have quiet : Cleanup.Pid1SignalsQuiet c.kernel := by
    rw [fields]; exact ⟨inv.endpoint.pid1Quiet.task,inv.endpoint.pid1Quiet.group⟩
  have actions : ProvableZdr.Gate.Proof.Files.defaultActions c.kernel := by rw [fields]; exact src.machine.defaultActions
  have parent := inv.endpoint.refined.machine.images.taskSpace _ atTask
  have regions := ParentRegions.of_growth src growth
  have range (a len) : c.kernel.pastEndStop? t.space .read a len = none := parent ▸ regions.noPast _ _ _
  cases writeTarget_of_slots inv src growth on d table with
  | nsm node target => exact checkedWriteNsm d b n row clean target
  | pipe id p target live => exact writePipeAttempt src growth on atTask phase row space d b n target live range clean active
  | socket id sock st target live proto =>
    apply checkedWriteSocket d b n row clean target
    apply scalarSocketWrite (f := d.openFile) d.openFilePresent target live proto rfl _ selected row phase space _ facts quiet actions clean active
    · change Socket.Message.effectiveFlags d.openFile 0 &&& ~~~(Socket.Message.MSG_DONTWAIT ||| Socket.Message.MSG_NOSIGNAL) = 0
      unfold Socket.Message.effectiveFlags; split <;> decide
    · exact ⟨by simpa only [Socket.Stream.scalar,Nat.zero_add] using Nat.min_le_right n.toNat maxRwCount,fun _ _ _ _ _ => range _ _⟩
  | file id md sz ps target present kind ordinary tmpfs seals contents =>
    apply checkedWriteFile d b n row clean target
    let f : FileContext c.kernel tab := {d with file := id,metadata := md,targetIsFile := target,metadataPresent := present}
    obtain ⟨lim,setting⟩ := src.machine.file7.limits
    have maps : c.kernel.hostFacts.fileIdentitiesMapped = .known true := by rw [fields]; exact congrArg Prod.fst setting
    obtain ⟨u,atU,group,_⟩ := inv.endpoint.pid1Process.task
    cases Option.some.inj (atU.symm.trans atTask)
    obtain ⟨p,atProc,_⟩ := inv.endpoint.pid1Process.group
    have found : c.kernel.process? .namespaceInit = some p := by rw [fields]; exact atProc
    have proc : c.kernel.currentProcess? = some p := by simp [KernelData.currentProcess?,row,group,found]
    have limAt : p.limits.get? RLIMIT_FSIZE = some lim := by
      have stored := congrArg Prod.snd setting
      simpa only [ProvableZdr.Gate.Proof.Files.writerLimits,atProc,Option.bind_some] using stored
    exact scalarFileWrite f b n kind ordinary tmpfs seals contents maps proc limAt row parent space regions clean active
      (fun ctx eq => (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteKernel
        ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.drops) src.machine on ctx (by rw [eq,fields]; rfl))

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
