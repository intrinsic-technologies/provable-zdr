import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExitRead
import ProvableZdr.Gate.Proof.Sub.ChildExec.NotifyParent

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

/-- The full isolation field covers all backed parent mappings. Compare the
same source address space with the two stores, including failed accesses. -/
theorem parentReads_allBytes {h s w k} (inv : Invariant installed h s w) (mi : MachineInv s)
    (reads : ParentReads s.external k) {sp} (vm : s.external.space? ⟨0⟩ = some sp)
    (access : AddressSpace.Access) (addr : Nat) :
    sp.readByte? k.backing access addr = sp.readByte? s.external.backing access addr := by
  cases atMap : sp.mappingAt? addr with
  | none => simp [AddressSpace.readByte?,AddressSpace.resolve,atMap]
  | some m =>
    cases back : m.backing with
    | none => simp [AddressSpace.readByte?,AddressSpace.resolve,atMap,back]
    | some pb =>
      have valid := (inv.sourceFacts.extra.prefixData mi).bssValid
      have kind := ParentBssValid.mapping_noFile (valid.noFileRegions sp vm) atMap
      have safe := inv.sourceFacts.extra.parentIsolation sp vm addr m pb atMap back
      obtain ⟨_,_,bytes⟩ := reads.page mi.peerPages.2 addr m pb (by simp [vm,atMap]) kind back safe
      simp only [AddressSpace.readByte?,AddressSpace.resolve,atMap,back,bind,Option.bind,Option.map_some,
        bytes _ (Nat.mod_lt _ (by decide))]

/-- An accepted child exit_group preserves reads from every parent mapping. -/
theorem exitGroup_parentBytes {h s w u answers tid r es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) {sp}
    (vm : s.external.space? ⟨0⟩ = some sp) (access : AddressSpace.Access) (addr : Nat) :
    sp.readByte? u.external.backing access addr = sp.readByte? s.external.backing access addr := by
  have pk := inv.sourceFacts.extra.prefixData mi
  have kept := PhaseWindows.ChildExitRead.exitGroup_kept mi pk call other nr ran
  obtain ⟨_,facts⟩ := mi.procs
  have out := (Procs.ExitGroupCall.dispatchResult mi facts call nr ran).1
  rw [KernelFrame.completed_exit out done_]
  exact parentReads_allBytes inv mi kept.reads vm access addr

end ProvableZdr.Gate.Proof.Sub.ChildExec
