import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WriteReadOnly
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WriteOther
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Cases
import ProvableZdr.Gate.Proof.Machine.CallPolicyWrites

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem pending_source {s : KernelState} {tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) :
    CallPolicy.Source s ⟨tid,(Engine.syscallNumber call.entry.context).toNat,Engine.syscallArguments call.entry.context,none⟩ := by
  by_cases parent : tid = pid1
  · subst tid
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    obtain ⟨pc,_,regs,_⟩ := mi.pid1Ctx.pending found phase
    exact .parent (pc := pc) rfl regs
  · by_cases image : childExecutable s tid = some 4
    · have facts := (mi.childCalls.engine.pending tid parent call image).1
      exact .engine parent image facts.allowed facts.args
    · exact .child parent image (mi.childCalls.gate.pending tid parent call image).allowed

/-- The only unresolved descriptor case is a writable boot marker in slot zero at
a pending write. A marker found through a read-only description fails in checkWrite. -/
def MarkerWriteExcluded (s : KernelState) {tid} (call : KernelData.PendingSyscall s.external tid) : Prop :=
  let raw := Engine.syscallArguments call.entry.context
  (raw.arg1.setWidth 32).toNat = 0 → ∀ f, Quiet.rawFile? s.external raw = some f →
    f.target = .file 6 → ¬ f.Writable

abbrev MarkerWrites : Prop :=
  ∀ {h s w tid}, Invariant installed h s w → MachineInv s → IoSites h s →
    ∀ call : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some call →
      (Engine.syscallNumber call.entry.context).toNat = 1 → MarkerWriteExcluded s call

/-- A scalar write either addresses a nonregular target, is refused by a
read-only description, or uses PID 1's writable model-file description. -/
inductive ScalarWriteTarget (s : KernelState) (tid : Tid) (raw : RawArguments) : Prop where
  | other : Quiet.Handlers.NoFileFd (raw.arg1.setWidth 32).toNat s.external → ScalarWriteTarget s tid raw
  | readOnly (f : OpenFile) : ¬ f.Writable → Files.WriteDescription s.external (raw.arg1.setWidth 32).toNat f →
      ScalarWriteTarget s tid raw
  | model (f : OpenFile) : tid = pid1 → Quiet.rawFile? s.external raw = some f → f.target = .file 7 →
      f.Writable → Files.WriteDescription s.external (raw.arg1.setWidth 32).toNat f → ScalarWriteTarget s tid raw

theorem scalarWriteTarget {s tid} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (number : (Engine.syscallNumber call.entry.context).toNat = 1) (marker : MarkerWriteExcluded s call) :
    ScalarWriteTarget s tid (Engine.syscallArguments call.entry.context) := by
  let raw := Engine.syscallArguments call.entry.context
  have hit {table fd f} (t : s.external.currentFileTable? = some table)
      (slot : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some fd)
      (look : s.external.openFiles.openFiles.get? fd.openFileId = some f) :
      Quiet.rawFile? s.external raw = some f := by
    simp only [Quiet.rawFile?,t,Option.bind_eq_bind,Option.bind_some,slot,look]
  by_cases reg : ∃ f id, Quiet.rawFile? s.external raw = some f ∧ f.target = .file id
  · obtain ⟨f,id,found,kind⟩ := reg
    have bound : Files.WriteDescription s.external (raw.arg1.setWidth 32).toNat f := by
      intro table atTable d num
      exact Option.some.inj ((hit atTable (num ▸ d.descriptorPresent) d.openFilePresent).symm.trans found)
    by_cases writable : f.Writable
    · let c : Call := ⟨tid,(Engine.syscallNumber call.entry.context).toNat,raw,none⟩
      have desc : descriptorFile? s tid (raw.arg1.setWidth 32).toNat = some f := by
        rwa [Quiet.rawFile_eq call.selected] at found
      have policy := CallPolicy.writeDescriptor (c := c) mi (pending_source mi call) (.inl number) desc
        (fun zero isMarker => marker zero f found isMarker writable)
      obtain ⟨rfl,parent⟩ := policy.2 id kind
      exact .model f parent found kind writable bound
    · exact .readOnly f writable bound
  · apply ScalarWriteTarget.other
    intro table fd f t slot look
    exact ⟨fun id kind => reg ⟨f,id,hit t slot look,kind⟩,(KernelFrame.callerTargets mi call _ _ _ _ t slot look).1⟩

theorem writeFileSystem_of_marker (marker : MarkerWrites) : ForNumber 1 FileSystemAway := by
  intro h s w tid answers r call inv mi sites pending number ran
  let raw := Engine.syscallArguments call.entry.context
  rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq number] at ran
  have same (eq : r.kernel.fileSystem = s.external.fileSystem) :
      FileSystemAway r.outcome tid raw s.external r.kernel := by
    intro ino away
    rw [eq]
    exact ⟨rfl,rfl⟩
  cases scalarWriteTarget mi call number (marker inv mi sites call pending number) with
  | other target => exact same (other_write_dispatch mi.sockets (KernelFrame.callerTargets mi call)
      target inv.endpoint.noKvm ran)
  | readOnly f ro bound => exact same (readonly_write_dispatch ro bound ran)
  | model f parent _ kind _ bound =>
    intro ino away
    exact regular_write_dispatch kind bound ran ino (away.resolve_left (not_not_intro parent))

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
