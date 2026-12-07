import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame.ForkCopy

/-- A child's original physical page is absent from both PID 1 and the file
cache. The cursor bound prevents either from acquiring it by new allocation. -/
structure ChildPage (k : KernelData) (pb : Nat) : Prop where
  parent : SpaceOmits k ⟨0⟩ pb
  files : pb ∉ k.fileSystem.pages
  allocated : pb < k.backing.nextPage

theorem ChildPage.of_frame {k u pb} (old : ChildPage k pb) (frame : PageFrame k u) : ChildPage u pb := by
  refine ⟨?_,?_,Nat.lt_of_lt_of_le old.allocated frame.cursor⟩
  · intro sp found q hit
    rcases frame.raw _ sp found q pb hit with ⟨v,i,vm,cell⟩ | file | fresh
    · exact old.parent v vm i cell
    · exact old.files file
    · exact Nat.not_le_of_lt old.allocated fresh.1
  · intro file
    rcases frame.files _ file with prior | fresh
    · exact old.files prior
    · exact Nat.not_le_of_lt old.allocated fresh.1

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
