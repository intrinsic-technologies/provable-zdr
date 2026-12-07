import P256.Proofs.Common.Instructions.Lea32

set_option autoImplicit false

namespace P256.Proofs.Common.Instructions.Lea32

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

theorem readSIB_noBase_run [Bindings] (s t u : RamState) (ctx : Instruction_Context)
    (ip : BitVec 64) (index : BitVec 4) (scale : BitVec 2) (disp : BitVec 32)
    (hindex : index ≠ 4) (hb3 : ctx.rex_b3 = 0) (hb4 : ctx.rex_b4 = 0)
    (hx3 : ctx.rex_x3 = regHigh index) (hx4 : ctx.rex_x4 = 0)
    (hseg : ctx.seg_prefix_present = false) (hm64 : ctx.is_mode64 = true)
    (hsib : (Mem_Fetch ip 8).run s =
      (.ok (AddrMode.sibByte 5 (some index) scale).toBitVec, t))
    (hmode : In64BitMode t) (hdisp : (Mem_Fetch (BitVec.add ip 1#64) 32).run t = (.ok disp, u)) :
    (Read_SIB ctx 0 1 ip).run s =
      (.ok (nullDataSegment u.DS, disp.signExtend 64, AddrMode.reg64 index t,
        ((2 ^ scale.toNat : Nat) : Int), BitVec.add ip 5#64, false), u) := by
  unfold Read_SIB
  refine (specM_bind_run _ _ hsib).trans ?_
  simp (config := { decide := true }) only [x86_runtime, pure_bind, Int.reduceToNat, Int.reduceSub,
    Int.reduceAdd, sibByte_toBitVec, append_hi, append_mid, append_lo, exp2_scale, hb3, hb4,
    hx3, hx4, concatBits_hi2, idxLow, concatBits_reg5, HOr.hOr, OrOp.or, strictOr,
    getEffectiveSegment_run ctx _ hseg hm64, setWidth5_ne4 index hindex]
  spec_run [Read_GPR => readGPR64_run _ _ hmode, MonadState.get => get_run _,
    Mem_Fetch => hdisp]

theorem effectiveAddress_noBase_run [Bindings] (s t u : RamState) (ctx : Instruction_Context)
    (ip : BitVec 64) (index : BitVec 4) (scale : BitVec 2) (disp : BitVec 32)
    (hindex : index ≠ 4) (hb3 : ctx.rex_b3 = 0) (hb4 : ctx.rex_b4 = 0)
    (hx3 : ctx.rex_x3 = regHigh index) (hx4 : ctx.rex_x4 = 0)
    (hseg : ctx.seg_prefix_present = false) (hm64 : ctx.is_mode64 = true)
    (hsib : (Mem_Fetch ip 8).run s =
      (.ok (AddrMode.sibByte 5 (some index) scale).toBitVec, t))
    (hmode : In64BitMode t) (hdisp : (Mem_Fetch (BitVec.add ip 1#64) 32).run t = (.ok disp, u)) :
    (Effective_Address 64 ctx 0 4 1 ip).run s =
      (.ok ((AddrMode.reg64 index t <<< scale.toNat) + disp.signExtend 64,
        nullDataSegment u.DS, BitVec.add ip 5#64, false, false), u) := by
  have hr := readSIB_noBase_run s t u ctx ip index scale disp hindex hb3 hb4 hx3 hx4 hseg
    hm64 hsib hmode hdisp
  unfold Effective_Address
  simp (config := { decide := true }) only [assert_eq_ite, ↓reduceIte, pure_bind]
  spec_run [Read_SIB => hr]
  rw [getEffectiveSegment_run ctx _ hseg hm64]
  have hm (x : BitVec 64) : x * BitVec.ofInt 64 (2 ^ scale.toNat) = x <<< scale.toNat := by
    simpa using mul_pow_shift x scale.toNat
  simp [nullDataSegment_idem, hm, BitVec.add_comm]

def leaR32NoBaseEffect (p : BitVec 64) (dst index : BitVec 5) (scale : Nat)
    (disp : BitVec 32) (s : RamState) : Effect :=
  { rip := p + 8
    writes := [⟨(Operand.reg dst : Operand 64),
      ((((Operand.reg index : Operand 64).read s <<< scale) +
        disp.signExtend 64).setWidth 32).setWidth 64⟩] }

end P256.Proofs.Common.Instructions.Lea32
