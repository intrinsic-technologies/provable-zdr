import ProvableZdr.Llama2c.Musl.Fmt.Print.PadWriter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

structure PadFooter (c : Call) (B : BitVec 64) (m : KernelData) : Prop where
  region : Region m B 312
  stack : c.rsp=B+304#64
  link : memLoad m (B+304#64) 64=c.ret
  bx : memLoad m (B+272#64) 64=word c.args 3
  bp : memLoad m (B+280#64) 64=word c.args 5
  r12 : memLoad m (B+288#64) 64=word c.args 12
  r13 : memLoad m (B+296#64) 64=word c.args 13

theorem padResume {d : Call} {o : CFG.Output Value KernelData Reg.count} (ret : d.Returns o)
    (pc : d.ret=padWriterPC) (s : List (Frame KernelData)) :
    Thread.ret image (padWriterFrame::s) o = .next (padAt 10 Fn.pad_part_0.b10 o.values o.store s) := by
  have tag := ret.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  unfold padWriterFrame
  rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookupPad]; rfl

theorem padFinish {c d : Call} {B} {mid : CFG.Output Value KernelData Reg.count}
    (child : PadWriterChild c B d) (ret : c.Returnable) (abi : d.Returns mid)
    (foot : PadFooter c B mid.store) :
    Runs (1+6) (padAt 10 Fn.pad_part_0.b10 mid.values mid.store)
      (fun o => c.Returns o ∧ o.store=mid.store ∧ o.values[22]=mid.values[22]) := by
  obtain ⟨_,sp,_,_,_,_,r14,r15,ctrl⟩ := abi
  have sp₀ : mid.values[4].get 64=B+8#64 := sp.trans (congrArg (·+8) child.sp)
  have last := ret.2
  apply Scan.Runs.stepK lookupPad 1
  case hN => decide
  case h =>
    rw [Thread.blockStep_enter lookupPad,Fn.pad_part_0.b10_eval]
    scan_simp [Thread.enter_of_func lookupPad,Fn.pad_part_0.ir]; rfl
  apply Scan.Runs.doneK lookupPad 6
  case hN => decide
  case h =>
    rw [Thread.blockStep_enter lookupPad,Fn.pad_part_0.b8_eval]
    scan_simp [sp₀,foot.region.rdL,foot.link,last]; rfl
  case q =>
    refine ⟨⟨rfl,?_,foot.bx,foot.bp,foot.r12,foot.r13,r14.trans child.r14,r15.trans child.r15,
      ctrl.trans child.ctrl⟩,rfl,rfl⟩
    change B+312#64=c.rsp+8; rw [foot.stack]; bv_omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
