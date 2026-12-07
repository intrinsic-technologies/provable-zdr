import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.encode.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Encode
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 0 (Fn.encode.instrs_b0 place_encode) := by
  chat_stack_block_ext [0, 8, 16, 24, 32, 40, 48, 88, 88, 88] ends chat_neutral_edge 67

private theorem b1 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 1 (Fn.encode.instrs_b1 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b2 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 2 (Fn.encode.instrs_b2 place_encode) := by
  chat_stack_block_ext [88, 88, 88] ends chat_call_edge 4 Fn.encode.t_b2 place_encode slots 59

private theorem b3 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 3 (Fn.encode.instrs_b3 place_encode) := by
  chat_stack_block_ext [88, 88, 88] ends chat_neutral_edge 4

private theorem b4 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 4 (Fn.encode.instrs_b4 place_encode) := by
  chat_stack_block_ext [88, 88, 88] ends chat_neutral_edge 4

private theorem b5 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 5 (Fn.encode.instrs_b5 place_encode) := by
  chat_stack_block_ext [88, 88, 88] ends chat_neutral_edge 4

private theorem b6 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 6 (Fn.encode.instrs_b6 place_encode) := by
  chat_stack_block_ext [88] ends chat_neutral_edge 4

private theorem b7 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 7 (Fn.encode.instrs_b7 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b8 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 8 (Fn.encode.instrs_b8 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88, 88, 88] ends chat_call_edge 4 Fn.encode.t_b8 place_encode slots 71

private theorem b9 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 9 (Fn.encode.instrs_b9 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88, 88] ends chat_call_edge 4 Fn.encode.t_b9 place_encode slots 67

private theorem b10 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 10 (Fn.encode.instrs_b10 place_encode) := by
  chat_stack_block_ext [88, 88] ends chat_neutral_edge 4

private theorem b11 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 11 (Fn.encode.instrs_b11 place_encode) := by
  chat_stack_block_ext [88, 88, 88] ends chat_neutral_edge 4

private theorem b12 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 12 (Fn.encode.instrs_b12 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b13 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 13 (Fn.encode.instrs_b13 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b14 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 14 (Fn.encode.instrs_b14 place_encode) := by
  chat_stack_block_ext [88, 88] ends chat_neutral_edge 4

private theorem b15 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 15 (Fn.encode.instrs_b15 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b16 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 16 (Fn.encode.instrs_b16 place_encode) := by
  chat_stack_block_ext [88, 88] ends chat_neutral_edge 4

private theorem b17 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 17 (Fn.encode.instrs_b17 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b18 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 18 (Fn.encode.instrs_b18 place_encode) := by
  chat_stack_block_ext [88, 88, 88] ends chat_neutral_edge 4

private theorem b19 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 19 (Fn.encode.instrs_b19 place_encode) := by
  chat_stack_block_ext [88, 88] ends chat_neutral_edge 4

private theorem b20 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 20 (Fn.encode.instrs_b20 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b21 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 21 (Fn.encode.instrs_b21 place_encode) := by
  chat_stack_block_ext [88, 48, 48, 40, 32, 24, 16, 8, 0] ends chat_neutral_edge 75

private theorem b22 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 22 (Fn.encode.instrs_b22 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b23 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 23 (Fn.encode.instrs_b23 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88, 88] ends chat_call_edge 4 Fn.encode.t_b23 place_encode slots 67

private theorem b24 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 24 (Fn.encode.instrs_b24 place_encode) := by
  chat_stack_block_ext [88, 88] ends chat_neutral_edge 4

private theorem b25 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 25 (Fn.encode.instrs_b25 place_encode) := by
  chat_stack_block_ext [88] ends chat_neutral_edge 4

private theorem b26 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 26 (Fn.encode.instrs_b26 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b27 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 27 (Fn.encode.instrs_b27 place_encode) := by
  chat_stack_block_ext [88] ends chat_neutral_edge 4

private theorem b28 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 28 (Fn.encode.instrs_b28 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88, 88] ends chat_call_edge 4 Fn.encode.t_b28 place_encode slots 67

private theorem b29 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 29 (Fn.encode.instrs_b29 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b30 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 30 (Fn.encode.instrs_b30 place_encode) := by
  chat_stack_block_ext [88, 88, 88] ends chat_neutral_edge 4

private theorem b31 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 31 (Fn.encode.instrs_b31 place_encode) := by
  chat_stack_block_ext [88, 88, 88] ends chat_neutral_edge 4

private theorem b32 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 32 (Fn.encode.instrs_b32 place_encode) := by
  chat_stack_block_ext [88, 88, 88] ends chat_neutral_edge 4

private theorem b33 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 33 (Fn.encode.instrs_b33 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b34 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 34 (Fn.encode.instrs_b34 place_encode) := by
  chat_stack_block_ext [88, 88, 88] ends chat_neutral_edge 4

private theorem b35 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 35 (Fn.encode.instrs_b35 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b36 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 36 (Fn.encode.instrs_b36 place_encode) := by
  chat_stack_block_ext [88, 88] ends chat_neutral_edge 4

private theorem b37 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 37 (Fn.encode.instrs_b37 place_encode) := by
  chat_stack_block_ext [88] ends chat_neutral_edge 4

private theorem b38 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 38 (Fn.encode.instrs_b38 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b39 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 39 (Fn.encode.instrs_b39 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b40 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 40 (Fn.encode.instrs_b40 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b41 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 41 (Fn.encode.instrs_b41 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b42 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 42 (Fn.encode.instrs_b42 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b43 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 43 (Fn.encode.instrs_b43 place_encode) := by
  chat_stack_block_ext [88, 88] ends chat_neutral_edge 4

private theorem b44 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 44 (Fn.encode.instrs_b44 place_encode) := by
  chat_stack_block_ext [88, 88] ends chat_neutral_edge 4

private theorem b45 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 45 (Fn.encode.instrs_b45 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88] ends chat_call_edge 4 Fn.encode.t_b45 place_encode slots 62

private theorem b46 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 46 (Fn.encode.instrs_b46 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b47 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 47 (Fn.encode.instrs_b47 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b48 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 48 (Fn.encode.instrs_b48 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88, 88, 88] ends chat_neutral_edge 4

private theorem b49 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 49 (Fn.encode.instrs_b49 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88] ends chat_call_edge 4 Fn.encode.t_b49 place_encode slots 61

private theorem b50 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 50 (Fn.encode.instrs_b50 place_encode) := by
  chat_stack_block_ext [88] ends chat_neutral_edge 4

private theorem b51 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 51 (Fn.encode.instrs_b51 place_encode) := by
  chat_stack_block_ext [88, 88] ends chat_neutral_edge 4

private theorem b52 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 52 (Fn.encode.instrs_b52 place_encode) := by
  chat_stack_block_ext [88, 88, 88, 88, 88] ends chat_call_edge 4 Fn.encode.t_b52 place_encode slots 63

private theorem b53 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 53 (Fn.encode.instrs_b53 place_encode) := by
  chat_stack_block_ext [88, 88] ends chat_call_edge 4 Fn.encode.t_b53 place_encode slots 57

private theorem b54 : BlockCertificateExt (Fn.encode.ir place_encode) "encode" 54 (Fn.encode.instrs_b54 place_encode) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.encode.instrs_b54 place_encode).map) live |>.elim

/-- All generated blocks of `encode`, in the order used by its image certificate. -/
theorem checked : SequenceExt (Fn.encode.ir place_encode) "encode" 0 Fn.encode.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.cons b40 (.cons b41 (.cons b42 (.cons b43 (.cons b44 (.cons b45 (.cons b46 (.cons b47 (.cons b48 (.cons b49 (.cons b50 (.cons b51 (.cons b52 (.cons b53 (.cons b54 (.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Encode
