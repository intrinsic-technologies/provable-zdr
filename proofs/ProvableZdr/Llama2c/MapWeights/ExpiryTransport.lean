import ProvableZdr.Llama2c.MapWeights.MallocRank
import ProvableZdr.Llama2c.Main.Cleanup.FreeRank

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition CallLegs Llama2c.Main.Cleanup Mallocng ScratchDepth.Interior Img

/-- The allocator-local cursor, reply history and rank all cross an accepted
    timer trigger at the exact physical successor. -/
theorem allocatorExpiryTransport {l : Launch} {S : CallsSpec false} {c : S.Ctx}
    {entry : List Decision} {start : State image} {stack : List (Frame KernelData)}
    {now : List Decision} {x y : State image} {acc : List (KernelState × Decision)}
    {n : Nat} {file : OpenFileId} {answers : List Syscalls.Answer}
    (inside : AllocatorInterior l instrs entry start stack now x)
    (history : NativeReplies l entry now acc)
    (rank : AllocatorRank l S c stack n acc x)
    (ranked : RankedReturn l entry start stack S c)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) :
    AllocatorInterior l instrs entry start stack (now ++ [.trigger file answers]) y ∧
      NativeReplies l entry (now ++ [.trigger file answers]) (replyAfter acc x.machine (.trigger file answers)) ∧
      AllocatorRank l S c stack n (replyAfter acc x.machine (.trigger file answers)) y := by
  have noRet : ¬AllocatorRetDecision l stack x (.trigger file answers) := by
    rintro ⟨_,_,_,bad,_⟩
    cases bad
  refine ⟨inside.step noRet go, history.step _, rank.expiry ranked inside go⟩
