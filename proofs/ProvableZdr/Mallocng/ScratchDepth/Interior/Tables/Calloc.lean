import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.calloc.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Calloc
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "calloc" 0 (Fn.calloc.instrs_b0 place_calloc) := by
  stack_block [0, 8, 8, 16, 24, 24] ends neutral_edge 61

private theorem b1 : BlockCertificate "calloc" 1 (Fn.calloc.instrs_b1 place_calloc) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b2 : BlockCertificate "calloc" 2 (Fn.calloc.instrs_b2 place_calloc) := by
  stack_block [24, 24, 24] ends call_edge 4 Fn.calloc.t_b2 place_calloc using Img.code

private theorem b3 : BlockCertificate "calloc" 3 (Fn.calloc.instrs_b3 place_calloc) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b4 : BlockCertificate "calloc" 4 (Fn.calloc.instrs_b4 place_calloc) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b5 : BlockCertificate "calloc" 5 (Fn.calloc.instrs_b5 place_calloc) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b6 : BlockCertificate "calloc" 6 (Fn.calloc.instrs_b6 place_calloc) := by
  stack_block [24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b7 : BlockCertificate "calloc" 7 (Fn.calloc.instrs_b7 place_calloc) := by
  stack_block [24] ends call_edge 4 Fn.calloc.t_b7 place_calloc using Img.code

private theorem b8 : BlockCertificate "calloc" 8 (Fn.calloc.instrs_b8 place_calloc) := by
  stack_block [24] ends neutral_edge 4

private theorem b9 : BlockCertificate "calloc" 9 (Fn.calloc.instrs_b9 place_calloc) := by
  stack_block [24] ends neutral_edge 4

private theorem b10 : BlockCertificate "calloc" 10 (Fn.calloc.instrs_b10 place_calloc) := by
  stack_block [24, 24, 16, 8, 0] ends return_edge 64 Fn.calloc.t_b10 place_calloc slots 67 68

private theorem b11 : BlockCertificate "calloc" 11 (Fn.calloc.instrs_b11 place_calloc) := by
  stack_block [24, 24] ends call_edge 4 Fn.calloc.t_b11 place_calloc using Img.code

private theorem b12 : BlockCertificate "calloc" 12 (Fn.calloc.instrs_b12 place_calloc) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b13 : BlockCertificate "calloc" 13 (Fn.calloc.instrs_b13 place_calloc) := by
  stack_block [24] ends neutral_edge 4

private theorem b14 : BlockCertificate "calloc" 14 (Fn.calloc.instrs_b14 place_calloc) := by
  stack_block [24] ends neutral_edge 4

private theorem b15 : BlockCertificate "calloc" 15 (Fn.calloc.instrs_b15 place_calloc) := by
  stack_block [24, 24] ends neutral_edge 4

private theorem b16 : BlockCertificate "calloc" 16 (Fn.calloc.instrs_b16 place_calloc) := by
  stack_block [24, 24, 24, 24, 24, 24, 24] ends neutral_edge 4

private theorem b17 : BlockCertificate "calloc" 17 (Fn.calloc.instrs_b17 place_calloc) := by
  stack_block [24] ends neutral_edge 4

private theorem b18 : BlockCertificate "calloc" 18 (Fn.calloc.instrs_b18 place_calloc) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b19 : BlockCertificate "calloc" 19 (Fn.calloc.instrs_b19 place_calloc) := by
  stack_block [24, 24, 24] ends call_edge 4 Fn.calloc.t_b19 place_calloc using Img.code

private theorem b20 : BlockCertificate "calloc" 20 (Fn.calloc.instrs_b20 place_calloc) := by
  stack_block [24, 24, 24, 24] ends neutral_edge 4

private theorem b21 : BlockCertificate "calloc" 21 (Fn.calloc.instrs_b21 place_calloc) := by
  stack_block [24, 24, 24] ends neutral_edge 4

private theorem b22 : BlockCertificate "calloc" 22 (Fn.calloc.instrs_b22 place_calloc) := by
  stack_block [24, 24, 24, 24, 16, 8, 0] ends neutral_edge 68

/-- All generated blocks of `calloc`, in the order used by its image certificate. -/
theorem checked : Sequence "calloc" 0 Fn.calloc.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.nil)))))))))))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Calloc
