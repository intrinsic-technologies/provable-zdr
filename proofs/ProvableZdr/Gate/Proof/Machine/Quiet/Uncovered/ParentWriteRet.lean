import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWrapper

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser Pid1Entries Census

/-- The write SYSCALL advances to its RET on the kernel reply. No selected parent instruction
lands there with PID 1 still selected in user mode. -/
theorem not_write_ret {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es) (on : Control.selected u) :
    u.RIP.toNat ≠ ReleasePC.writeRet := by
  intro target
  have atRet : u.RIP.toNat ∈ [ReleasePC.writeRet] := List.mem_singleton.mpr target
  set_option maxRecDepth 65536 in
  have sweep : All.allEntries.all (intoOk [] [ReleasePC.writeRet]) = true := by decide +kernel
  set_option maxRecDepth 65536 in
  have calls : All.allEntries.all (callOk [ReleasePC.writeRet]) = true := by decide +kernel
  rcases into_genS _ _ sweep calls (by decide +kernel) inv src sel run on atRet with hit | ⟨f,tail,head,call,dest⟩
  · exact List.not_mem_nil hit
  rcases readCall_continuation (head ▸ List.mem_cons_self) call with ⟨_,pc⟩ | ⟨_,pc⟩
  all_goals rw [dest,pc] at target; exact absurd target (by decide)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
