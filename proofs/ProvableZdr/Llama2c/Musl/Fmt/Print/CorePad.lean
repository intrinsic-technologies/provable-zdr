import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputTail
import ProvableZdr.Llama2c.Musl.Fmt.Print.PadExit

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

abbrev corePadPC := 0x40bb61#64
abbrev corePadFrame : Frame KernelData := .call "printf_core" 546 (some ⟨64,corePadPC⟩)
abbrev corePadLink (m : KernelData) (B : BitVec 64) (n : Nat) :=
  memStore (memStore (memStore m (B+96#64) (u32 n)) (B+128#64) 0#64) (B-8#64) corePadPC

private theorem callPC : place_printf_core.pc Fn.printf_core.code 2083=corePadPC := by decide +kernel

/-- Only integer zero enters this helper. It receives precision one and
a zero-length payload, and its caller saves the current count and span. -/
theorem padCall {v m B n f} (fr : Region m B 336) (sp : v[4].get 64=B)
    (bp : v[5].get 64=B+320#64) (cnt : v[8].get 64=u64 n) (len : v[10].get 64=0#64)
    (payload : v[1].get 64=0#64) (one : memLoad m (B+136#64) 32=1#32)
    (file : memLoad m (B+144#64) 64=f) (wr : Writable code m (B-8#64) 8)
    (s : List (Frame KernelData)) :
    ∃ d : Call, d.mem=corePadLink m B n ∧ d.rsp=B-8#64 ∧ d.ret=corePadPC ∧
      word d.args 7=f ∧ word d.args 6=48 ∧ word d.args 2=1 ∧ word d.args 1=0 ∧
      d.args[3]=v[3] ∧ d.args[5]=v[5] ∧ d.args[12]=v[12] ∧ d.args[13]=v[13] ∧
      d.args[14]=v[14] ∧ d.args[15]=v[15] ∧ d.args[22]=v[22] ∧ savedControls d.args=savedControls v ∧
      (coreAt 545 Fn.printf_core.b545 v m s).blockStep image =
        .ofOption (Thread.enterFn image "pad.part.0" d.args d.mem (corePadFrame::s)) := by
  have push := ((KeptBytes.store m (B+96#64) (u32 n)).trans (KeptBytes.store _ (B+128#64) 0#64)).writable wr
  refine ⟨⟨?_,corePadLink m B n⟩,rfl,?rsp,?pc,?f,?char,?one,?len,?_,?_,?_,?_,?_,?_,?_,?_,?edge⟩
  case edge =>
    rw [Thread.blockStep_enter lookupCore,Fn.printf_core.b545_eval]
    scan_simp [sp,bp,fr.rdL,fr.wrL,narrowCount,cnt,len,one,file,push,callPC,corePadLink]; rfl
  case pc => exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ push
  case len => exact payload
  all_goals rfl

theorem padContinuation {v m B n} (fr : Region m B 336) (bp : v[5].get 64=B+320#64)
    (count : memLoad m (B+96#64) 32=u32 n) (empty : memLoad m (B+128#64) 64=0)
    (fit : n≤intMax) :
    Walk (16+0) (block 546 Fn.printf_core.b546 v m) 547 Fn.printf_core.b547
      (fun w m' => TailRegs v w ∧ m'=m ∧ word w 8=u64 n ∧ word w 10=0) := by
  emit_step Fn.printf_core.b546_eval [bp,fr.rdL,count,empty,widenCount fit]
  exact Walk.here ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
