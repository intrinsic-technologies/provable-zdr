import P256.Proofs.Ecdh.Table.Sites
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Guards

set_option maxRecDepth 16384

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Ecdh.Table
attribute [local instance] bodyBindings

local macro "table_move_to " pc:num " keeping " live:term:arg : tactic =>
  `(tactic| apply RegisterEffect.Sequence.cons (target := $pc) (after := $live) (action := .keep)
      (by check_register_row) (fun _ h => h))

/-- MOV and LEA preserve the incoming flags in every register block of the eight-point table. -/
theorem ecdh_table_registers {first last count} (live : StatusFlag → Prop)
    (known : (first,last,count) ∈ registerBlocks) : RegisterEffect.Sequence table count
      (Extracted.textAddress + BitVec.ofNat 64 first) live (Extracted.textAddress + BitVec.ofNat 64 last) live := by
  simp only [registerBlocks,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals cases h
  · table_move_to 0x100155 keeping live
    table_move_to 0x10015d keeping live
    table_move_to 0x100165 keeping live
    table_move_to 0x10016d keeping live
    table_move_to 0x100172 keeping live
    table_move_to 0x100175 keeping live
    table_move_to 0x100178 keeping live
    exact .stop
  · table_move_to 0x10017e keeping live
    table_move_to 0x100181 keeping live
    exact .stop
  · table_move_to 0x10018b keeping live
    table_move_to 0x10018e keeping live
    table_move_to 0x100191 keeping live
    exact .stop
  · table_move_to 0x10019c keeping live
    table_move_to 0x1001a1 keeping live
    table_move_to 0x1001a4 keeping live
    table_move_to 0x1001a7 keeping live
    exact .stop
  · table_move_to 0x1001ad keeping live
    table_move_to 0x1001b0 keeping live
    exact .stop
  · table_move_to 0x1001ba keeping live
    table_move_to 0x1001bd keeping live
    table_move_to 0x1001c0 keeping live
    exact .stop
  · table_move_to 0x1001c8 keeping live
    table_move_to 0x1001cb keeping live
    table_move_to 0x1001ce keeping live
    exact .stop
  · table_move_to 0x1001d9 keeping live
    table_move_to 0x1001de keeping live
    table_move_to 0x1001e1 keeping live
    table_move_to 0x1001e4 keeping live
    exact .stop
  · table_move_to 0x1001ea keeping live
    table_move_to 0x1001ed keeping live
    exact .stop
  · table_move_to 0x1001f7 keeping live
    table_move_to 0x1001fa keeping live
    table_move_to 0x1001fd keeping live
    exact .stop
  · table_move_to 0x100205 keeping live
    table_move_to 0x100208 keeping live
    table_move_to 0x10020b keeping live
    exact .stop
  · table_move_to 0x100216 keeping live
    table_move_to 0x10021b keeping live
    table_move_to 0x10021e keeping live
    table_move_to 0x100221 keeping live
    exact .stop
  · table_move_to 0x100227 keeping live
    table_move_to 0x10022a keeping live
    exact .stop
  · table_move_to 0x100234 keeping live
    table_move_to 0x100237 keeping live
    table_move_to 0x10023a keeping live
    exact .stop
  · table_move_to 0x100242 keeping live
    table_move_to 0x10024a keeping live
    table_move_to 0x10024d keeping live
    exact .stop
  · table_move_to 0x100258 keeping live
    table_move_to 0x10025d keeping live
    table_move_to 0x100260 keeping live
    table_move_to 0x100263 keeping live
    exact .stop
  · table_move_to 0x100269 keeping live
    table_move_to 0x10026c keeping live
    exact .stop
  · table_move_to 0x100276 keeping live
    table_move_to 0x100279 keeping live
    table_move_to 0x10027c keeping live
    exact .stop
  · table_move_to 0x100284 keeping live
    table_move_to 0x10028c keeping live
    table_move_to 0x10028f keeping live
    exact .stop
  · table_move_to 0x10029a keeping live
    table_move_to 0x10029f keeping live
    table_move_to 0x1002a2 keeping live
    table_move_to 0x1002a5 keeping live
    exact .stop
  · table_move_to 0x1002ab keeping live
    table_move_to 0x1002ae keeping live
    exact .stop
  · table_move_to 0x1002b8 keeping live
    table_move_to 0x1002bb keeping live
    table_move_to 0x1002be keeping live
    exact .stop
  · table_move_to 0x1002c6 keeping live
    table_move_to 0x1002ce keeping live
    table_move_to 0x1002d1 keeping live
    exact .stop
  · table_move_to 0x1002d7 keeping live
    table_move_to 0x1002da keeping live
    exact .stop
  · table_move_to 0x1002e4 keeping live
    table_move_to 0x1002ec keeping live
    table_move_to 0x1002ef keeping live
    exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body
