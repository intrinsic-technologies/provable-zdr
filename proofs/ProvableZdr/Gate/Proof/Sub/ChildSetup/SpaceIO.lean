import ProvableZdr.Gate.Proof.Sub.ChildSetup.ExitSpace
import ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedMemory

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.GateSpace
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame ChildExecPath KfFields

private instance (sid : AddressSpaceId) : RetryWalk.Property (GateSpace sid) where
  tables old _ spaces _ _ _ _ := old.of_eq (by simp only [KernelData.space?,spaces])
  task old _ _ _ _ := old
  stores := GateSpace.stores
  queue _ _ old := old
  fatal {k} pid proc status members old := old.of_eq (by
    simp only [KernelData.space?,(Stored.groupExit k pid proc status members).spaces])
  reap _ _ _ old := old
  grow upper old := old.grows (.grow .refl _ _ _ _ upper)

/-- File synchronization changes page records and their backing. The executable
and the VM regions that classify those pages remain those of the original space. -/
theorem sync {k sid} (old : GateSpace sid k) (file : FileId) : GateSpace sid (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact old
  generalize hx : k.fillHoles file _ = v
  obtain ⟨spaces,_⟩ : v.spaces = k.spaces ∧ v.tasks = k.tasks := hx ▸
    (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedMemory ProvableZdr.Gate.Proof.Sub.KfFields.Spaces.fill_tables) k file _
  split
  · intro sp hit
    change (v.spaces.map _)[sid]? = some sp at hit
    rw [Std.TreeMap.getElem?_map,Option.map_eq_some_iff] at hit
    obtain ⟨before,found,rfl⟩ := hit
    exact old before (by change k.spaces[sid]? = _; rwa [spaces] at found)
  · exact old.of_eq (by simp only [KernelData.space?,spaces])

private instance (sid : AddressSpaceId) : FileIO.RegularEdits (GateSpace sid) where
  tables old _ spaces _ _ := old.of_eq (by simp only [KernelData.space?,spaces])
  sync file old := old.sync file

theorem io {s : KernelState} {tid answers r sid} (old : GateSpace sid s.external) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    GateSpace sid r.kernel :=
  FileIO.dispatch (F := GateSpace sid) mi old call number ran

theorem resume {s u : KernelState} {tid answers es sid} (old : GateSpace sid s.external) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : GateSpace sid u.external :=
  RetryWalk.preserve (F := GateSpace sid) mi old step

end ProvableZdr.Gate.Proof.Sub.ChildSetup.GateSpace
