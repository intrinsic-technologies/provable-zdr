import AesGcm.Proofs.CFG.Lift.Eval
import AesGcm.Proofs.CFG.Lift.Footprint
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple

namespace AesGcm.Proofs.Machine.Instructions

open X86 X86.Machine X86.UserProcess AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift _root_.X86Proofs

@[aes_cfg_eval] theorem Operand.read_byteReg_get (t : RamState) (src : BitVec 3) :
    (Operand.byteReg src).read t =
      if src.toNat < 4 then ((Reg.gpr ((src.setWidth 2).setWidth 5)).read t).get 8
      else (((Reg.gpr ((src.setWidth 2).setWidth 5)).read t).get 64).extractLsb' 8 8 := by
  rw [Operand.read_byteReg]
  simp [byteRegGpr, Reg.read, Value.get, Operand.read]

theorem movM8R8NoRexEffect_footprint (p : BitVec 64) (len : Nat) (src : BitVec 3)
    (am : AddrMode) :
    EffectFootprint p (movM8R8NoRexEffect p len src am)
      (([.gpr ((src.setWidth 2).setWidth 5)] : List Reg) ++ addrRegs am) [] [.rip] :=
  ⟨.ofLocal movM8R8NoRexEffect_local,
    by aes_lift_reads [movM8R8NoRexEffect, storeEffect, Operand.read_byteReg_get],
    by aes_lift_closed, by aes_lift_params,
    by aes_lift_components [movM8R8NoRexEffect, storeEffect_components]⟩

@[aes_cfg_eval ↓] aes_theorem_by movM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64)
    (len : Nat) (src : BitVec 3) (am : AddrMode) (R : List Reg)
    (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p
      (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1)
      (movM8R8NoRexEffect p len src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · aes_lift_value [movM8R8NoRexEffect, storeEffect, Operand.read_byteReg_get]
  · simp only [movM8R8NoRexEffect, storeEffect_components]
    rfl

end AesGcm.Proofs.Machine.Instructions
