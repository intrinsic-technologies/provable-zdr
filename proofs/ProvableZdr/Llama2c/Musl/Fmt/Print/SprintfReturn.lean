import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfSetup

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

theorem vsnprintfResume {inner : Call} {o : CFG.Output Value KernelData Reg.count} (abi : inner.Returns o)
    (pc : inner.ret=vsnprintfPC) (s : List (Frame KernelData)) :
    Thread.ret image (vsnprintfChildFrame::s) o=.next (vsnprintfAt 5 Fn.vsnprintf.b5 o.values o.store s) := by
  have tag := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  unfold vsnprintfChildFrame; rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookupVsnprintf]; rfl

/-- vsnprintf returns the vfprintf count in RAX and restores the stack
after releasing the 280-byte string FILE frame. -/
theorem vsnprintfFinish {d inner : Call} {B m} {mid : CFG.Output Value KernelData Reg.count}
    (child : SnFileChild d B m inner) (sp : d.rsp=B+1096#64) (ret : d.Returnable) (abi : inner.Returns mid)
    (read : Readable mid.store (B+1096#64) 8) (pc : memLoad mid.store (B+1096#64) 64=d.ret) :
    Runs 4 (vsnprintfAt 5 Fn.vsnprintf.b5 mid.values mid.store) (fun o =>
      d.Returns o ∧ o.store=mid.store ∧ word o.values 0=word mid.values 0) := by
  have rsp : mid.values[4].get 64=B+816#64 := by
    rw [show mid.values[4].get 64=inner.rsp+8 from abi.2.1,child.sp]; bv_omega
  have low := ret.2
  apply Scan.Runs.doneK lookupVsnprintf 4
  · rw [Thread.blockStep_enter lookupVsnprintf,Fn.vsnprintf.b5_eval]
    scan_simp [rsp,read,pc,low]; rfl
  · refine ⟨⟨rfl,?_,child.saved.trans abi.2.2⟩,rfl,rfl⟩
    change B+1104#64=d.rsp+8; rw [sp]; bv_omega
  · decide

end ProvableZdr.Llama2c.Musl.Fmt.Print
