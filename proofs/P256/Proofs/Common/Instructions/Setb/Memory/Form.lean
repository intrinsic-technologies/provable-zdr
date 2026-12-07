import X86Proofs.Instructions.Setcc.Generated.M8.Form
import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.Store
import P256.Proofs.Common.Instructions.Setb.Form

namespace P256.Proofs.Common.Instructions.Setb

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

theorem setcc_m8_form [Bindings] (s t : RamState) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3) (opcode : BitVec 8)
    (haddr : ctx.address_size = 64) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (isStack isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address 64 ctx mod rm 1 ip).run s = (.ok (off, flatData isStack, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address 64 isRip off next = .ok addr)
    (ht : DataReady t) (hw : MemWritable t addr 1) :
    (X86.Instructions.SETB_MEMb ip ctx mod rm opcode).run s =
      (.ok (), writeResult (dataAccess t "store") (.mem addr : Operand 8)
        (setccValue (opcode.extractLsb' 0 4) t) next) :=
  X86Proofs.setcc_m8_form s t ip ctx mod rm opcode haddr hlock off next addr
    (flatData isStack) isRip hea hrip addr (SegAccess.flat isStack addr) ht ⟨hw.low, hw.mem, hw.tables⟩

end P256.Proofs.Common.Instructions.Setb
