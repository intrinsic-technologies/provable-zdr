import ProvableZdr.Gate.Contracts.Reply.ParentDispatch
import ProvableZdr.Gate.Contracts.Launch.ForkCall
import ProvableZdr.Gate.Contracts.Launch.StatusCut
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ReadAccess

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls
namespace MarkerHistory

/-- Stack-growth retries can change the address space before the read. They
preserve the descriptor and pipe tables through the actual handler entry. -/
theorem read_dispatch {k : KernelData} {raw : RawArguments} {ans cpu r}
    (ran : Syscalls.execute k 0 raw ans cpu = .ok r) :
    ∃ ctx final, ctx.kernel.currentFileTable? = k.currentFileTable? ∧ ctx.kernel.openFiles = k.openFiles ∧
      ctx.kernel.pipes = k.pipes ∧
      (Files.Read.execute (.decode raw)).run ctx = .ok (r.outcome,final) := by
  let body := Files.Read.execute (Files.Read.Arguments.decode raw)
  have known : catalog.lookup (0 : BitVec 64) = some (fun args => growingStacks (Files.Read.execute (.decode args))) := rfl
  obtain ⟨_,exec⟩ := catalog_body_run known ran
  let tables := fun (kk : KernelData) => kk.currentFileTable? = k.currentFileTable? ∧
    kk.openFiles = k.openFiles ∧ kk.pipes = k.pipes
  apply Contracts.Attempt.growing_stacks_post body tables (fun out _ => ∃ ctx final,
    ctx.kernel.currentFileTable? = k.currentFileTable? ∧ ctx.kernel.openFiles = k.openFiles ∧
      ctx.kernel.pipes = k.pipes ∧ body.run ctx = .ok (out,final)) _ _ _ exec
  · intro ctx out final eq run
    exact ⟨ctx,final,eq.1,eq.2.1,eq.2.2,run⟩
  · intro kk id start count permissions kind eq
    unfold StackGrowth.grow
    split <;> exact eq
  · exact ⟨rfl,rfl,rfl⟩

end MarkerHistory
end ProvableZdr.Gate.Proof
