import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Private

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack

/-- Both the CPU's code fetch and the task's readable memory use the same
backing page. A missing PTE or missing backing has the same result on both sides. -/
private theorem reads_at {b d : BackingStore} (sp : AddressSpace) (a : Nat)
    (keep : ∀ m pb, sp.mappingAt? a = some m → m.backing = some pb →
      d.read pb (a % BackingStore.pageSize) = b.read pb (a % BackingStore.pageSize)) :
    LinuxUserProofs.Memory.byte sp d a = LinuxUserProofs.Memory.byte sp b a ∧
    sp.readByte? d .read a = sp.readByte? b .read a := by
  unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location AddressSpace.readByte? AddressSpace.resolve
  cases mapped : sp.mappingAt? a with
  | none => simp
  | some m =>
    cases page : m.backing with
    | none => simp [page]
    | some pb => simp [page,keep m pb mapped page]

/-- PID 1's CPU step preserves every byte of the old child's space, including
the return stack, the descriptor spill and the whole executable. -/
theorem parent_run_reads {h s w u i es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (select : Control.selected s) (other : tid ≠ pid1) (isolated : PrivateMappings s tid)
    (step : Engine.step P s (.run i) = .next u es) {later} (after_ : u.external.task? tid = some later) :
    ∀ a, taskByte u tid a = taskByte s tid a := by
  obtain ⟨t,found,sid⟩ := ((KernelFrame.run mi step).pages mi.peerPages.2).tasks _ _ after_
  have spaces := parent_run_space inv mi select step (mi.peerPages.2.peers _ _ other found).1
  intro a
  simp only [taskByte,after_,found,Option.bind_eq_bind,Option.bind_some,← sid,spaces]
  cases vm : s.external.space? t.space with
  | none => rfl
  | some sp =>
    have read := reads_at (b := s.external.backing) (d := u.external.backing) sp a fun m pb mapped back =>
      ((isolated _ found _ vm _ _ _ mapped back).parent_run inv mi select.1 step).2 _ (Nat.mod_lt _ (by decide))
    simp only [Option.bind_some,read.2]

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
