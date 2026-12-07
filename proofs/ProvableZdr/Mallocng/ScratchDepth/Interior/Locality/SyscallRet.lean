import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Img.Fn.__syscall_ret
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.SyscallRet
open X86.UserProcess X86Proofs.VM LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem b0 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__syscall_ret.b0 π) := by
  local_instructions Fn.__syscall_ret.b0

private theorem b1 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__syscall_ret.b1 π) := by
  local_instructions Fn.__syscall_ret.b1

private theorem b2 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__syscall_ret.b2 π) := by
  local_instructions Fn.__syscall_ret.b2

private theorem b3 (cm : CodeMap) (π : Placement) : ExpiryLocal cm (Fn.__syscall_ret.b3 π) := by
  local_instructions Fn.__syscall_ret.b3

/-- Every registered block of `__syscall_ret` commutes with an accepted timer expiry. -/
theorem blocks : ∀ b body, (Fn.__syscall_ret.ir place___syscall_ret).blocks b = some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _ _)
    (expiryLocal_table_node _ _ _ _ (b1 _ _)
      (expiryLocal_table_node _ _ _ _ (b3 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
      (expiryLocal_table_nil _))
    (expiryLocal_table_node _ _ _ _ (b2 _ _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.SyscallRet
