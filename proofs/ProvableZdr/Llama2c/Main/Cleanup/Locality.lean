import ProvableZdr.Llama2c.Main.Cleanup.Epilogue
import LinuxUserProofs.VM.TimerExpiry

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

set_option maxRecDepth 16000
set_option maxHeartbeats 650000

/-- Each lifted operation in main's epilogue and the following CRT call
commutes with an accepted timer expiry, including the call's stack write. -/
theorem epilogueLocality :
    ExpiryLocal Img.code (Img.Fn.main.b30 Img.place_main) ∧
      ExpiryLocal Img.code (Img.Fn.libc_start_main_stage2.b2 Img.place_libc_start_main_stage2) := by
  constructor
  · unfold Img.Fn.main.b30
    repeat' apply expiryLocal_cons
    all_goals first | trivial | intro args k file st dl tm
    all_goals first
      | rfl
      | (apply out_eval_expired (F:=[]); apply LocalWith.ofLocal; solve | simp only [x86_local])
      | (rw [exec_rip_kernel (by intro t; rfl),exec_rip_kernel (by intro t; rfl)]; rfl)
      | (rw [exec_pop_kernel (by intro t; rfl),exec_pop_kernel (by intro t; rfl)]; simp only [read_opState_expired,readable_expired]; split <;> rfl)
      | (rw [exec_ret_kernel (by intro t; rfl),exec_ret_kernel (by intro t; rfl)]; simp only [read_opState_expired,readable_expired,memLoad_expiredKernel]; split <;> rfl)
  · unfold Img.Fn.libc_start_main_stage2.b2
    repeat' apply expiryLocal_cons
    all_goals first | trivial | intro args k file st dl tm
    all_goals first
      | rfl
      | (apply out_eval_expired (F:=[]); apply LocalWith.ofLocal; solve | simp only [x86_local])
      | (rw [exec_rip_kernel (by intro t; rfl),exec_rip_kernel (by intro t; rfl)]; rfl)
      | (simp only [callEffect_exec_kernel,read_opState_expired,writable_expired,memStore_expiredKernel]; split <;> rfl)
      | (rw [OpOn.eval_out_kernel,OpOn.eval_out_kernel]; simp only [Op.state, stateOf_replace_external _ _ k (expiredKernel k file st dl tm)]; rfl)

end ProvableZdr.Llama2c.Main.Cleanup
