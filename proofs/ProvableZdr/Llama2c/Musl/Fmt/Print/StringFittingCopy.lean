import ProvableZdr.Llama2c.Musl.Fmt.Print.RegionCopy
import ProvableZdr.Llama2c.Musl.Stdio.FwritexCopyReturn

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio StackWords Fwritex

/-- The fitting branch of __fwritex calls memcpy, then updates the FILE in
block 5. The source, destination and scratch slot may belong to different
regions of an otherwise aliased address space. -/
theorem stringFittingCopy {c v m} (g : CopyWindow m (word v 5) (word v 7) (word v 14) (childSlot c))
    (sp : word v 4=c.rsp-40) (df : v[22].get 1=0) (s : List (Frame KernelData)) :
    ∃ w k, StepsLe image (Memcpy.bound (word v 14).toNat+4) (Fwritex.block 4 Fn.__fwritex.b4 v m s)
      (Fwritex.block 5 Fn.__fwritex.b5 w k s) ∧ CopyResult c v w m k := by
  have link : v[4].get 64-8=childSlot c := by change word v 4-8=_; rw [sp]; unfold childSlot slot; dsimp; bv_omega
  have edge : ∃ d, CopyActivation d m (word v 5) (word v 7) (word v 14) (childSlot c) copyPC ∧
      CalleeSavedKept v d.args ∧ d.args[22]=v[22] ∧ (Fwritex.block 4 Fn.__fwritex.b4 v m s).blockStep image=
      .ofOption (Thread.enterFn image "memcpy" d.args d.mem (.call "__fwritex" 5 (some ⟨64,copyPC⟩)::s)) := by
    rw [Thread.blockStep_enter Fwritex.lookup,Fn.__fwritex.b4_eval,link,image_code,ite_eq_left g.linkWrite]
    refine ⟨⟨?_,?_⟩,?a,?saved,?dir,?step⟩
    case step => rfl
    case a => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    case saved => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    case dir => rfl
  obtain ⟨d,a,saved,dir,call_⟩ := edge
  have pre := a.pre g (dir ▸ df) (by decide)
  obtain ⟨o,post,path⟩ := StepsLe.call memcpy_region_within (c:=d) Fwritex.lookup call_ pre
  obtain ⟨frame,bytes⟩ := a.copied g post
  obtain ⟨abi,_,direction,_,_⟩ := post
  have tag := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) (a.ret g))
  have accept : Frame.accepts (some ⟨64,copyPC⟩) o.tag=true := by rw [tag]; decide
  have enter : Thread.enter image "__fwritex" 5 o.values o.store s=some (Fwritex.block 5 Fn.__fwritex.b5 o.values o.store s) := by
    rw [Thread.enter_of_func Fwritex.lookup]; rfl
  refine ⟨_,_,(path _ accept enter).mono ?_,saved.trans abi.2.2,?_,direction.trans dir,frame,bytes⟩
  · change max 1 (Fn.__fwritex.counts 4).length+(Memcpy.bound (word d.args 2).toNat+1)≤_
    rw [a.amount,show max 1 (Fn.__fwritex.counts 4).length=3 by decide]; omega
  · rw [abi.2.1,a.sp]; unfold childSlot slot; dsimp; bv_omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
