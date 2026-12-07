import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Img.Fn.locking_putc_constprop_0.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LockingPutcConstprop0
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "locking_putc.constprop.0" 0 (Fn.locking_putc_constprop_0.instrs_b0 place_locking_putc_constprop_0) := by
  chat_stack_block [0, 8, 8, 8, 8, 8, 8] ends chat_neutral_edge 55

private theorem b1 : BlockCertificate "locking_putc.constprop.0" 1 (Fn.locking_putc_constprop_0.instrs_b1 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8, 8] ends chat_neutral_edge 4

private theorem b2 : BlockCertificate "locking_putc.constprop.0" 2 (Fn.locking_putc_constprop_0.instrs_b2 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8, 8] ends chat_neutral_edge 4

private theorem b3 : BlockCertificate "locking_putc.constprop.0" 3 (Fn.locking_putc_constprop_0.instrs_b3 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8, 8] ends chat_neutral_edge 4

private theorem b4 : BlockCertificate "locking_putc.constprop.0" 4 (Fn.locking_putc_constprop_0.instrs_b4 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b5 : BlockCertificate "locking_putc.constprop.0" 5 (Fn.locking_putc_constprop_0.instrs_b5 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8, 8, 8, 8] ends chat_neutral_edge 4

private theorem b6 : BlockCertificate "locking_putc.constprop.0" 6 (Fn.locking_putc_constprop_0.instrs_b6 place_locking_putc_constprop_0) := by
  chat_stack_block [8] ends chat_neutral_edge 4

private theorem b7 : BlockCertificate "locking_putc.constprop.0" 7 (Fn.locking_putc_constprop_0.instrs_b7 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b8 : BlockCertificate "locking_putc.constprop.0" 8 (Fn.locking_putc_constprop_0.instrs_b8 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8, 0] ends chat_return_edge 58 Fn.locking_putc_constprop_0.t_b8 place_locking_putc_constprop_0 slots 61

private theorem b9 : BlockCertificate "locking_putc.constprop.0" 9 (Fn.locking_putc_constprop_0.instrs_b9 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8] ends chat_call_edge 4 Fn.locking_putc_constprop_0.t_b9 place_locking_putc_constprop_0 slots 57

private theorem b10 : BlockCertificate "locking_putc.constprop.0" 10 (Fn.locking_putc_constprop_0.instrs_b10 place_locking_putc_constprop_0) := by
  chat_stack_block [8] ends chat_neutral_edge 4

private theorem b11 : BlockCertificate "locking_putc.constprop.0" 11 (Fn.locking_putc_constprop_0.instrs_b11 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8, 8] ends chat_call_edge 4 Fn.locking_putc_constprop_0.t_b11 place_locking_putc_constprop_0 slots 59

private theorem b12 : BlockCertificate "locking_putc.constprop.0" 12 (Fn.locking_putc_constprop_0.instrs_b12 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b13 : BlockCertificate "locking_putc.constprop.0" 13 (Fn.locking_putc_constprop_0.instrs_b13 place_locking_putc_constprop_0) := by
  chat_stack_block [8, 8] ends chat_neutral_edge 4

private theorem b14 : BlockCertificate "locking_putc.constprop.0" 14 (Fn.locking_putc_constprop_0.instrs_b14 place_locking_putc_constprop_0) := by
  chat_stack_block [8] ends chat_neutral_edge 4

private theorem b15 : BlockCertificate "locking_putc.constprop.0" 15 (Fn.locking_putc_constprop_0.instrs_b15 place_locking_putc_constprop_0) := by
  chat_stack_block [8] ends chat_neutral_edge 4

/-- All generated blocks of `locking_putc.constprop.0`, in the order used by its image certificate. -/
theorem checked : Sequence "locking_putc.constprop.0" 0 Fn.locking_putc_constprop_0.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.nil))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.LockingPutcConstprop0
