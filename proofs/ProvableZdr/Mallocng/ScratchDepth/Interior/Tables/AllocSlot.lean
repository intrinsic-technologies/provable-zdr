import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Llama2c.Img.Fn.alloc_slot.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.AllocSlot
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificate "alloc_slot" 0 (Fn.alloc_slot.instrs_b0 place_alloc_slot) := by
  stack_block [0, 8, 8, 16, 16, 16, 24, 24, 32, 32, 40, 48, 88, 88, 88] ends neutral_edge 77

private theorem b1 : BlockCertificate "alloc_slot" 1 (Fn.alloc_slot.instrs_b1 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b2 : BlockCertificate "alloc_slot" 2 (Fn.alloc_slot.instrs_b2 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b3 : BlockCertificate "alloc_slot" 3 (Fn.alloc_slot.instrs_b3 place_alloc_slot) := by
  stack_block [88] ends neutral_edge 4

private theorem b4 : BlockCertificate "alloc_slot" 4 (Fn.alloc_slot.instrs_b4 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b5 : BlockCertificate "alloc_slot" 5 (Fn.alloc_slot.instrs_b5 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b6 : BlockCertificate "alloc_slot" 6 (Fn.alloc_slot.instrs_b6 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b7 : BlockCertificate "alloc_slot" 7 (Fn.alloc_slot.instrs_b7 place_alloc_slot) := by
  stack_block [88] ends neutral_edge 4

private theorem b8 : BlockCertificate "alloc_slot" 8 (Fn.alloc_slot.instrs_b8 place_alloc_slot) := by
  stack_block [88] ends neutral_edge 4

private theorem b9 : BlockCertificate "alloc_slot" 9 (Fn.alloc_slot.instrs_b9 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b10 : BlockCertificate "alloc_slot" 10 (Fn.alloc_slot.instrs_b10 place_alloc_slot) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.alloc_slot.instrs_b10 place_alloc_slot).map) live |>.elim

private theorem b11 : BlockCertificate "alloc_slot" 11 (Fn.alloc_slot.instrs_b11 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b12 : BlockCertificate "alloc_slot" 12 (Fn.alloc_slot.instrs_b12 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b13 : BlockCertificate "alloc_slot" 13 (Fn.alloc_slot.instrs_b13 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b14 : BlockCertificate "alloc_slot" 14 (Fn.alloc_slot.instrs_b14 place_alloc_slot) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.alloc_slot.instrs_b14 place_alloc_slot).map) live |>.elim

private theorem b15 : BlockCertificate "alloc_slot" 15 (Fn.alloc_slot.instrs_b15 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b16 : BlockCertificate "alloc_slot" 16 (Fn.alloc_slot.instrs_b16 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b17 : BlockCertificate "alloc_slot" 17 (Fn.alloc_slot.instrs_b17 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b18 : BlockCertificate "alloc_slot" 18 (Fn.alloc_slot.instrs_b18 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b19 : BlockCertificate "alloc_slot" 19 (Fn.alloc_slot.instrs_b19 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b20 : BlockCertificate "alloc_slot" 20 (Fn.alloc_slot.instrs_b20 place_alloc_slot) := by
  stack_block [88] ends neutral_edge 4

private theorem b21 : BlockCertificate "alloc_slot" 21 (Fn.alloc_slot.instrs_b21 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b22 : BlockCertificate "alloc_slot" 22 (Fn.alloc_slot.instrs_b22 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b23 : BlockCertificate "alloc_slot" 23 (Fn.alloc_slot.instrs_b23 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b24 : BlockCertificate "alloc_slot" 24 (Fn.alloc_slot.instrs_b24 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b25 : BlockCertificate "alloc_slot" 25 (Fn.alloc_slot.instrs_b25 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b26 : BlockCertificate "alloc_slot" 26 (Fn.alloc_slot.instrs_b26 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b27 : BlockCertificate "alloc_slot" 27 (Fn.alloc_slot.instrs_b27 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b28 : BlockCertificate "alloc_slot" 28 (Fn.alloc_slot.instrs_b28 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b29 : BlockCertificate "alloc_slot" 29 (Fn.alloc_slot.instrs_b29 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b30 : BlockCertificate "alloc_slot" 30 (Fn.alloc_slot.instrs_b30 place_alloc_slot) := by
  stack_block [88] ends neutral_edge 4

private theorem b31 : BlockCertificate "alloc_slot" 31 (Fn.alloc_slot.instrs_b31 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b32 : BlockCertificate "alloc_slot" 32 (Fn.alloc_slot.instrs_b32 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b33 : BlockCertificate "alloc_slot" 33 (Fn.alloc_slot.instrs_b33 place_alloc_slot) := by
  stack_block [88, 48, 40, 32, 24, 16, 8, 0] ends return_edge 73 Fn.alloc_slot.t_b33 place_alloc_slot slots 76 77

private theorem b34 : BlockCertificate "alloc_slot" 34 (Fn.alloc_slot.instrs_b34 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b35 : BlockCertificate "alloc_slot" 35 (Fn.alloc_slot.instrs_b35 place_alloc_slot) := by
  stack_block [88] ends neutral_edge 4

private theorem b36 : BlockCertificate "alloc_slot" 36 (Fn.alloc_slot.instrs_b36 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b37 : BlockCertificate "alloc_slot" 37 (Fn.alloc_slot.instrs_b37 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b38 : BlockCertificate "alloc_slot" 38 (Fn.alloc_slot.instrs_b38 place_alloc_slot) := by
  stack_block [88] ends neutral_edge 4

private theorem b39 : BlockCertificate "alloc_slot" 39 (Fn.alloc_slot.instrs_b39 place_alloc_slot) := by
  stack_block [88] ends neutral_edge 4

private theorem b40 : BlockCertificate "alloc_slot" 40 (Fn.alloc_slot.instrs_b40 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b41 : BlockCertificate "alloc_slot" 41 (Fn.alloc_slot.instrs_b41 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b42 : BlockCertificate "alloc_slot" 42 (Fn.alloc_slot.instrs_b42 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b43 : BlockCertificate "alloc_slot" 43 (Fn.alloc_slot.instrs_b43 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b44 : BlockCertificate "alloc_slot" 44 (Fn.alloc_slot.instrs_b44 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b45 : BlockCertificate "alloc_slot" 45 (Fn.alloc_slot.instrs_b45 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b46 : BlockCertificate "alloc_slot" 46 (Fn.alloc_slot.instrs_b46 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b47 : BlockCertificate "alloc_slot" 47 (Fn.alloc_slot.instrs_b47 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b48 : BlockCertificate "alloc_slot" 48 (Fn.alloc_slot.instrs_b48 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b49 : BlockCertificate "alloc_slot" 49 (Fn.alloc_slot.instrs_b49 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b50 : BlockCertificate "alloc_slot" 50 (Fn.alloc_slot.instrs_b50 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b51 : BlockCertificate "alloc_slot" 51 (Fn.alloc_slot.instrs_b51 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b52 : BlockCertificate "alloc_slot" 52 (Fn.alloc_slot.instrs_b52 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b53 : BlockCertificate "alloc_slot" 53 (Fn.alloc_slot.instrs_b53 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b54 : BlockCertificate "alloc_slot" 54 (Fn.alloc_slot.instrs_b54 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b55 : BlockCertificate "alloc_slot" 55 (Fn.alloc_slot.instrs_b55 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b56 : BlockCertificate "alloc_slot" 56 (Fn.alloc_slot.instrs_b56 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b57 : BlockCertificate "alloc_slot" 57 (Fn.alloc_slot.instrs_b57 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b58 : BlockCertificate "alloc_slot" 58 (Fn.alloc_slot.instrs_b58 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b59 : BlockCertificate "alloc_slot" 59 (Fn.alloc_slot.instrs_b59 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b60 : BlockCertificate "alloc_slot" 60 (Fn.alloc_slot.instrs_b60 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b61 : BlockCertificate "alloc_slot" 61 (Fn.alloc_slot.instrs_b61 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b62 : BlockCertificate "alloc_slot" 62 (Fn.alloc_slot.instrs_b62 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b63 : BlockCertificate "alloc_slot" 63 (Fn.alloc_slot.instrs_b63 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b64 : BlockCertificate "alloc_slot" 64 (Fn.alloc_slot.instrs_b64 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b65 : BlockCertificate "alloc_slot" 65 (Fn.alloc_slot.instrs_b65 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88] ends call_edge 4 Fn.alloc_slot.t_b65 place_alloc_slot using Img.code

private theorem b66 : BlockCertificate "alloc_slot" 66 (Fn.alloc_slot.instrs_b66 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b67 : BlockCertificate "alloc_slot" 67 (Fn.alloc_slot.instrs_b67 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b68 : BlockCertificate "alloc_slot" 68 (Fn.alloc_slot.instrs_b68 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b69 : BlockCertificate "alloc_slot" 69 (Fn.alloc_slot.instrs_b69 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b70 : BlockCertificate "alloc_slot" 70 (Fn.alloc_slot.instrs_b70 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b71 : BlockCertificate "alloc_slot" 71 (Fn.alloc_slot.instrs_b71 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b72 : BlockCertificate "alloc_slot" 72 (Fn.alloc_slot.instrs_b72 place_alloc_slot) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.alloc_slot.instrs_b72 place_alloc_slot).map) live |>.elim

private theorem b73 : BlockCertificate "alloc_slot" 73 (Fn.alloc_slot.instrs_b73 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b74 : BlockCertificate "alloc_slot" 74 (Fn.alloc_slot.instrs_b74 place_alloc_slot) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.alloc_slot.instrs_b74 place_alloc_slot).map) live |>.elim

private theorem b75 : BlockCertificate "alloc_slot" 75 (Fn.alloc_slot.instrs_b75 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b76 : BlockCertificate "alloc_slot" 76 (Fn.alloc_slot.instrs_b76 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b77 : BlockCertificate "alloc_slot" 77 (Fn.alloc_slot.instrs_b77 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b78 : BlockCertificate "alloc_slot" 78 (Fn.alloc_slot.instrs_b78 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b79 : BlockCertificate "alloc_slot" 79 (Fn.alloc_slot.instrs_b79 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b80 : BlockCertificate "alloc_slot" 80 (Fn.alloc_slot.instrs_b80 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b81 : BlockCertificate "alloc_slot" 81 (Fn.alloc_slot.instrs_b81 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b82 : BlockCertificate "alloc_slot" 82 (Fn.alloc_slot.instrs_b82 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b83 : BlockCertificate "alloc_slot" 83 (Fn.alloc_slot.instrs_b83 place_alloc_slot) := by
  stack_block [88] ends neutral_edge 4

private theorem b84 : BlockCertificate "alloc_slot" 84 (Fn.alloc_slot.instrs_b84 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b85 : BlockCertificate "alloc_slot" 85 (Fn.alloc_slot.instrs_b85 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b86 : BlockCertificate "alloc_slot" 86 (Fn.alloc_slot.instrs_b86 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b87 : BlockCertificate "alloc_slot" 87 (Fn.alloc_slot.instrs_b87 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b88 : BlockCertificate "alloc_slot" 88 (Fn.alloc_slot.instrs_b88 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b89 : BlockCertificate "alloc_slot" 89 (Fn.alloc_slot.instrs_b89 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b90 : BlockCertificate "alloc_slot" 90 (Fn.alloc_slot.instrs_b90 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b91 : BlockCertificate "alloc_slot" 91 (Fn.alloc_slot.instrs_b91 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b92 : BlockCertificate "alloc_slot" 92 (Fn.alloc_slot.instrs_b92 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b93 : BlockCertificate "alloc_slot" 93 (Fn.alloc_slot.instrs_b93 place_alloc_slot) := by
  stack_block [88] ends neutral_edge 4

private theorem b94 : BlockCertificate "alloc_slot" 94 (Fn.alloc_slot.instrs_b94 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b95 : BlockCertificate "alloc_slot" 95 (Fn.alloc_slot.instrs_b95 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b96 : BlockCertificate "alloc_slot" 96 (Fn.alloc_slot.instrs_b96 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b97 : BlockCertificate "alloc_slot" 97 (Fn.alloc_slot.instrs_b97 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b98 : BlockCertificate "alloc_slot" 98 (Fn.alloc_slot.instrs_b98 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b99 : BlockCertificate "alloc_slot" 99 (Fn.alloc_slot.instrs_b99 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b100 : BlockCertificate "alloc_slot" 100 (Fn.alloc_slot.instrs_b100 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b101 : BlockCertificate "alloc_slot" 101 (Fn.alloc_slot.instrs_b101 place_alloc_slot) := by
  stack_block [88, 88, 88] ends call_edge 4 Fn.alloc_slot.t_b101 place_alloc_slot using Img.code

private theorem b102 : BlockCertificate "alloc_slot" 102 (Fn.alloc_slot.instrs_b102 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b103 : BlockCertificate "alloc_slot" 103 (Fn.alloc_slot.instrs_b103 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b104 : BlockCertificate "alloc_slot" 104 (Fn.alloc_slot.instrs_b104 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b105 : BlockCertificate "alloc_slot" 105 (Fn.alloc_slot.instrs_b105 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b106 : BlockCertificate "alloc_slot" 106 (Fn.alloc_slot.instrs_b106 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b107 : BlockCertificate "alloc_slot" 107 (Fn.alloc_slot.instrs_b107 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b108 : BlockCertificate "alloc_slot" 108 (Fn.alloc_slot.instrs_b108 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b109 : BlockCertificate "alloc_slot" 109 (Fn.alloc_slot.instrs_b109 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b110 : BlockCertificate "alloc_slot" 110 (Fn.alloc_slot.instrs_b110 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b111 : BlockCertificate "alloc_slot" 111 (Fn.alloc_slot.instrs_b111 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b112 : BlockCertificate "alloc_slot" 112 (Fn.alloc_slot.instrs_b112 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b113 : BlockCertificate "alloc_slot" 113 (Fn.alloc_slot.instrs_b113 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b114 : BlockCertificate "alloc_slot" 114 (Fn.alloc_slot.instrs_b114 place_alloc_slot) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.alloc_slot.instrs_b114 place_alloc_slot).map) live |>.elim

private theorem b115 : BlockCertificate "alloc_slot" 115 (Fn.alloc_slot.instrs_b115 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b116 : BlockCertificate "alloc_slot" 116 (Fn.alloc_slot.instrs_b116 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b117 : BlockCertificate "alloc_slot" 117 (Fn.alloc_slot.instrs_b117 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b118 : BlockCertificate "alloc_slot" 118 (Fn.alloc_slot.instrs_b118 place_alloc_slot) := by
  intro live
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.alloc_slot.instrs_b118 place_alloc_slot).map) live |>.elim

private theorem b119 : BlockCertificate "alloc_slot" 119 (Fn.alloc_slot.instrs_b119 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b120 : BlockCertificate "alloc_slot" 120 (Fn.alloc_slot.instrs_b120 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b121 : BlockCertificate "alloc_slot" 121 (Fn.alloc_slot.instrs_b121 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b122 : BlockCertificate "alloc_slot" 122 (Fn.alloc_slot.instrs_b122 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b123 : BlockCertificate "alloc_slot" 123 (Fn.alloc_slot.instrs_b123 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b124 : BlockCertificate "alloc_slot" 124 (Fn.alloc_slot.instrs_b124 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b125 : BlockCertificate "alloc_slot" 125 (Fn.alloc_slot.instrs_b125 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b126 : BlockCertificate "alloc_slot" 126 (Fn.alloc_slot.instrs_b126 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b127 : BlockCertificate "alloc_slot" 127 (Fn.alloc_slot.instrs_b127 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b128 : BlockCertificate "alloc_slot" 128 (Fn.alloc_slot.instrs_b128 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

private theorem b129 : BlockCertificate "alloc_slot" 129 (Fn.alloc_slot.instrs_b129 place_alloc_slot) := by
  stack_block [88, 88, 88] ends neutral_edge 4

private theorem b130 : BlockCertificate "alloc_slot" 130 (Fn.alloc_slot.instrs_b130 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends neutral_edge 4

private theorem b131 : BlockCertificate "alloc_slot" 131 (Fn.alloc_slot.instrs_b131 place_alloc_slot) := by
  stack_block [88, 88, 88, 88] ends call_edge 4 Fn.alloc_slot.t_b131 place_alloc_slot using Img.code

private theorem b132 : BlockCertificate "alloc_slot" 132 (Fn.alloc_slot.instrs_b132 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b133 : BlockCertificate "alloc_slot" 133 (Fn.alloc_slot.instrs_b133 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b134 : BlockCertificate "alloc_slot" 134 (Fn.alloc_slot.instrs_b134 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b135 : BlockCertificate "alloc_slot" 135 (Fn.alloc_slot.instrs_b135 place_alloc_slot) := by
  stack_block [88, 88, 88, 88, 88] ends neutral_edge 4

private theorem b136 : BlockCertificate "alloc_slot" 136 (Fn.alloc_slot.instrs_b136 place_alloc_slot) := by
  stack_block [88, 88] ends neutral_edge 4

/-- All generated blocks of `alloc_slot`, in the order used by its image certificate. -/
theorem checked : Sequence "alloc_slot" 0 Fn.alloc_slot.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 (.cons b16 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.cons b21 (.cons b22 (.cons b23 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.cons b30 (.cons b31 (.cons b32 (.cons b33 (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.cons b39 (.cons b40 (.cons b41 (.cons b42 (.cons b43 (.cons b44 (.cons b45 (.cons b46 (.cons b47 (.cons b48 (.cons b49 (.cons b50 (.cons b51 (.cons b52 (.cons b53 (.cons b54 (.cons b55 (.cons b56 (.cons b57 (.cons b58 (.cons b59 (.cons b60 (.cons b61 (.cons b62 (.cons b63 (.cons b64 (.cons b65 (.cons b66 (.cons b67 (.cons b68 (.cons b69 (.cons b70 (.cons b71 (.cons b72 (.cons b73 (.cons b74 (.cons b75 (.cons b76 (.cons b77 (.cons b78 (.cons b79 (.cons b80 (.cons b81 (.cons b82 (.cons b83 (.cons b84 (.cons b85 (.cons b86 (.cons b87 (.cons b88 (.cons b89 (.cons b90 (.cons b91 (.cons b92 (.cons b93 (.cons b94 (.cons b95 (.cons b96 (.cons b97 (.cons b98 (.cons b99 (.cons b100 (.cons b101 (.cons b102 (.cons b103 (.cons b104 (.cons b105 (.cons b106 (.cons b107 (.cons b108 (.cons b109 (.cons b110 (.cons b111 (.cons b112 (.cons b113 (.cons b114 (.cons b115 (.cons b116 (.cons b117 (.cons b118 (.cons b119 (.cons b120 (.cons b121 (.cons b122 (.cons b123 (.cons b124 (.cons b125 (.cons b126 (.cons b127 (.cons b128 (.cons b129 (.cons b130 (.cons b131 (.cons b132 (.cons b133 (.cons b134 (.cons b135 (.cons b136 (.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.AllocSlot
