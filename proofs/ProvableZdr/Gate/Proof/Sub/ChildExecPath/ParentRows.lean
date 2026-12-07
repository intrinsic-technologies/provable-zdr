import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentCopies

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame

namespace ParentMemory

theorem task_read {s u : KernelState} {tid t} (frame : ParentMemory s.external u.external)
    (alloc : PageAlloc s.external) (other : tid ≠ pid1) (old : PrivateMappings s tid)
    (found : u.external.task? tid = some t) (a : Nat) : taskByte u tid a = taskByte s tid a := by
  obtain ⟨v,was,same⟩ := (frame.pages alloc).tasks _ _ found
  have off := (alloc.peers _ _ other was).1
  simp only [taskByte,found,was,Option.bind_eq_bind,Option.bind_some,← same,frame.space v.space off]
  cases vm : s.external.space? v.space with
  | none => rfl
  | some sp =>
    have pair := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.PeerBytes
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.reads_at) (b := s.external.backing) (d := u.external.backing) sp a
      fun m pb hit back => frame.read pb (old _ was _ vm _ _ _ hit back) _ (Nat.mod_lt _ (by decide))
    simp only [Option.bind_some,pair.2]

end ParentMemory
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
