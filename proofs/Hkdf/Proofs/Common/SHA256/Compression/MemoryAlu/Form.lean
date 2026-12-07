import X86Proofs.Instructions.Add.Generated.MR.Form
import X86Proofs.Instructions.Add.Generated.RM.Form
import X86Proofs.Instructions.Xor.Generated.MR.Form
import X86Proofs.Instructions.Xor.Generated.M8R8.Form
import X86Proofs.Instructions.Xor.Generated.M8Imm8.Form
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Form
import X86Proofs.Instructions.Xor.Generated.RM.Form
import X86Proofs.Instructions.Add.Operation

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

theorem add_m_r_form [Bindings] (s t : RamState) (ip : BitVec 64) (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : ctx.operand_size = n) (haddr : ctx.address_size = 64)
    (off next addr : BitVec 64) (isStack isRip : Bool)
    {baseUsesRsp : Bool} (hea : (Effective_Address 64 ctx mod rm 1 ip).run s = (.ok (off, flatData isStack, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address 64 isRip off next = .ok addr)
    (ht : DataReady t) (hmode : In64BitMode t)
    (hlow : addr.toNat + n / 8 ≤ 2^32)
    (hmem : ∀ i, i < n / 8 → (t.external[addr + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.ADD_MEMv_GPRv ip ctx mod reg rm).run s =
      let src : Operand n := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeRmwOutputs t addr (addSpec
        ((Operand.mem addr : Operand n).read t) (src.read t)) 0 next) := by
  exact X86Proofs.add_m_r_form s t ip ctx mod reg rm n hn hsize haddr off next addr
    _ isRip hea hrip addr (SegAccess.flat _ _) ht hmode hlow hmem hmem

theorem add_r_m_form [Bindings] (s t : RamState) (ip : BitVec 64) (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : ctx.operand_size = n) (haddr : ctx.address_size = 64)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (isStack isRip : Bool)
    {baseUsesRsp : Bool} (hea : (Effective_Address 64 ctx mod rm 1 ip).run s = (.ok (off, flatData isStack, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address 64 isRip off next = .ok addr)
    (ht : DataReady t) (hmode : In64BitMode t)
    (hlow : addr.toNat + n / 8 ≤ 2^32)
    (hmem : ∀ i, i < n / 8 → (t.external[addr + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.ADD_GPRv_MEMv ip ctx mod reg rm).run s =
      let dst : Operand n := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      let u := dataAccess t "load"
      (.ok (), writeOutputs u dst
        (addSpec (dst.read t) ((Operand.mem addr : Operand n).read t)) 0
        next) := by
  exact X86Proofs.add_r_m_form s t ip ctx mod reg rm n hn hsize haddr hlock off next addr
    _ isRip hea hrip addr (SegAccess.flat _ _) ht hmode hlow hmem

end Hkdf.Proofs.Common.SHA256.Compression
