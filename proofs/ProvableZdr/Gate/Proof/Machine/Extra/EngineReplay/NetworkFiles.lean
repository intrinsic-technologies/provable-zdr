import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkQueries
import ProvableZdr.Gate.TraceProofs.MissingDescriptor

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection

/-- For read, readv, close and seek only occupied descriptors still need a handler.
A missing descriptor resolves at the same table slot on each side of a network step. -/
def NetworkFilePackets : Prop :=
  ∀ {h s w id event u log tid t entry}, Invariant installed h s w → SourceFacts h s →
    EngineAt s tid → s.external.current = some tid → s.external.task? tid = some t →
    t.phase = .syscall entry → t.signalPending = false → ChildEngineEntry entry →
    (Engine.syscallNumber entry.context).toNat ∈ [0,1,2,3,8,9,10,11,12,19,20,231] →
    ((Engine.syscallNumber entry.context).toNat = 8 → (Engine.syscallArguments entry.context).arg1 = 3) →
    (∀ c : FileDescriptorCall, Engine.syscallNumber entry.context = c.number →
      (descriptorId s tid ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat).isSome = true) →
    Engine.step P s (.network id event) = .next u log →
    ∀ answers next events, Engine.step P u (.reply answers) = .next next events →
      ∃ old es, Engine.step P s (.reply answers) = .next old es

theorem networkOtherOfFiles (remaining : NetworkFilePackets) : NetworkOtherPackets := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule allowed step answers next events reply
  let fd := ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat
  by_cases occupied : ∀ c : FileDescriptorCall, Engine.syscallNumber entry.context = c.number →
      (descriptorId s tid fd).isSome = true
  · exact remaining inv src engine selected row phase quiet rule allowed.1 allowed.2 occupied step answers next events reply
  · obtain ⟨call,bad⟩ := Classical.not_forall.mp occupied
    obtain ⟨number,empty⟩ := Classical.not_imp.mp bad
    obtain ⟨f,stdin⟩ := src.extra.engineOccupied tid t engine.1 row (by simp [phase]) engine.2 0 (by simp)
    cases tbl : s.external.fileTable? t.fileTable with
    | none => simp [descriptorFile?,row,tbl] at stdin
    | some table =>
      have emptySlot : table.descriptors.get? fd = none := by
        cases atFd : table.descriptors.get? fd with
        | none => rfl
        | some slot =>
          exact (empty (by simp only [descriptorId,row,tbl,atFd,Option.bind_eq_bind,Option.bind_some]; rfl)).elim
      have files : s.external.currentFileTable? = some table := by
        simp [KernelData.currentFileTable?,KernelData.currentTask?,selected,row,tbl]
      have mapped : s.external.currentSpace?.isSome = true := by
        have exe := engine.2
        cases sp : s.external.space? t.space with
        | none => simp [row,sp] at exe
        | some space => simp [KernelData.currentSpace?,KernelData.currentTask?,selected,row,sp]
      have beforeMissing : MissingDescriptor call s.external (Engine.syscallArguments entry.context) :=
        ⟨⟨table,files,emptySlot⟩,fun _ => mapped⟩
      have view := network_view step
      obtain ⟨tasks,spaces,_,current,tables,_⟩ := network_child_tables step
      have sameFiles : u.external.currentFileTable? = s.external.currentFileTable? := by
        simp only [KernelData.currentFileTable?,KernelData.currentTask?,KernelData.task?,KernelData.fileTable?,
          current,selected,Option.bind_some,tasks,tables]
      have sameSpace : u.external.currentSpace? = s.external.currentSpace? := by
        simp only [KernelData.currentSpace?,KernelData.currentTask?,KernelData.task?,KernelData.space?,
          current,selected,Option.bind_some,tasks,spaces]
      have afterMissing : MissingDescriptor call u.external (Engine.syscallArguments entry.context) :=
        ⟨⟨table,sameFiles.trans files,emptySlot⟩,fun _ => sameSpace ▸ mapped⟩
      have afterRow : u.external.task? tid = some t := by
        simpa only [KernelData.task?,(network_child_tables step).1] using row
      obtain ⟨_,facts⟩ := src.machine.procs
      have before : StartupCall.Pending s tid t entry :=
        ⟨selected,row,phase,src.machine.seccomp _ _ row,quiet,src.machine.childCalls.refresh facts.tasks row,src.machine.pid1.noKvm⟩
      have after : StartupCall.Pending u tid t entry :=
        ⟨(current_of_socket_view view).trans selected,afterRow,phase,before.filters,quiet,before.refresh,network_noKvm before.kvm view⟩
      obtain ⟨_,_,_,old,_,_⟩ := pair_missing_descriptor after before call ((maskedSyscallNumber entry).trans number)
        afterMissing beforeMissing (bytes_of_socket_view view soloPorts.sink) reply
      exact ⟨_,_,old⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
