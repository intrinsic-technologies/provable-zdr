import ProvableZdr.Llama2c.Musl.Fmt.Print.StringStart
import ProvableZdr.Llama2c.Img.Evals279

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

abbrev signPtr := 0x413129#64
abbrev stringBodyMem (m : KernelData) (B : BitVec 64) (l : Nat) :=
  memStore (memStore (memStore m (B+136#64) (u32 l)) (B+112#64) (u32 l)) (B+64#64) signPtr

private theorem prefixAddr : place_printf_core.pc Fn.printf_core.code 609 + 7 +
    (place_printf_core.rel32 Fn.printf_core.code 16).signExtend 64 = signPtr := by decide +kernel

/-- The %s continuation reloads the count and width, tests the NUL at
the pointer returned by the scan, and sets up an empty sign and exactly
the string bytes for the two common output calls. -/
theorem stringBody {v m B p n l} (fr : Region m B 336)
    (bp : v[5].get 64=B+320#64) (ptr : v[14].get 64=p) (length : v[0].get 64=u64 l)
    (count : memLoad m (B+112#64) 32=u32 n) (width : memLoad m (B+136#64) 32=0#32)
    (empty : v[12].get 64=0#64) (flags : v[13].get 64=0#64)
    (fitN : n≤intMax) (fitL : l≤intMax) (rd : Readable m (p+u64 l) 1) (nul : memLoad m (p+u64 l) 8=0) :
    Walk (16+(16+(16+0))) (block 171 Fn.printf_core.b171 v m) 155 Fn.printf_core.b155
      (fun w m' => LoopRegs v w ∧ m'=stringBodyMem m B l ∧ w[3]=v[3] ∧ w[8].get 64=u64 n ∧
        w[9].get 64=0 ∧ w[10].get 64=u64 l ∧ w[11].get 64=0 ∧ w[13].get 64=0 ∧ w[14].get 64=p) := by
  have extend : ((u64 l).setWidth 32).signExtend 64 = u64 l := by rw [narrowCount]; exact extendCount fitL
  have diff : p+u64 l-p = u64 l := by bv_omega
  emit_step Fn.printf_core.b171_eval [bp,fr.rdL,ptr,length,count,width,rd,nul,widenCount fitN]
  emit_step Fn.printf_core.b167_eval [ptr,diff,flags,bp,fr.wrL,extend,beq_self_eq_true]
  emit_step Fn.printf_core.b168_eval [bp,empty,fr.wrL,prefixAddr,narrowCount]
  refine Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,?_,rfl,rfl,rfl,?_,rfl,rfl,ptr⟩
  all_goals first | rfl | (try dsimp only [Vector.getElem_mk,List.getElem_toArray,List.getElem_cons_succ,
    List.getElem_cons_zero,value_get_mk]; simp only [narrowCount,ptr,diff,prefixAddr,value_get_mk])

end ProvableZdr.Llama2c.Musl.Fmt.Print
