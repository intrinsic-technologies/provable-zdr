import ProvableZdr.Llama2c.Musl.Fmt.Print.PadEntry

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

abbrev padFilled (c : Call) (B : BitVec 64) :=
  memStore (memStore (padFillLink c B) (B+8#64) 48#8) (B+8#64) 48#8

structure PadFilledRegs (c : Call) (B : BitVec 64) (v : Regs) : Prop where
  sp : word v 4=B+8#64
  bx : word v 3=1
  file : word v 5=word c.args 7
  n : word v 12=1
  buf : word v 13=B+8#64
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  df : v[22]=c.args[22]
  ctrl : savedControls v=savedControls c.args

theorem padFill (c : Call) {B} (fr : Region c.mem B 312) (sp : c.rsp=B+304#64)
    (pad : c.args[6].get 64=48) (prec : c.args[2].get 64=1) (length : c.args[1].get 64=0) :
    ∃ w, StepsLe image (16+(16+1)) (padAt 0 Fn.pad_part_0.b0 c.args c.mem)
      (padAt 1 Fn.pad_part_0.b1 w (padFilled c B)) ∧ PadFilledRegs c B w := by
  obtain ⟨d,h,edge⟩ := padFillEntry c fr sp pad prec length
  have hs : Memory.space d.mem=Memory.space c.mem := by rw [h.memory]; simp only [padFillLink,space_memStore]
  have r := fr.ofSpace hs
  have pc : d.ret=padPC := by
    change memLoad d.mem d.rsp 64=_
    rw [h.memory,h.rsp]; unfold padFillLink
    apply memLoad_memStore_kernel code _ _ (by decide) (by decide) _
    exact fr.wr0L (by simp only [space_memStore]) (by decide)
  have ready : padByteSpec.pre d d.args d.mem := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,?_⟩,?_,h.one,?_,?_⟩
    · rw [h.rsp]; exact r.rd0L rfl (by decide)
    · rw [pc]; decide
    · rw [h.byte]; decide
    · rw [h.dest]; exact r.wrL rfl (by decide)
    · rw [h.rsp,h.dest]
      simpa using r.apartAt 0 8 8 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨o,⟨abi,mem,df⟩,path⟩ := StepsLe.call padByteWithin (c:=d) lookupPad edge ready
  have tag := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  have accept : Frame.accepts (some (⟨64,padPC⟩ : Value)) o.tag=true := by rw [tag]; decide
  have resume := path (padAt 1 Fn.pad_part_0.b1 o.values o.store) accept (by rw [Thread.enter_of_func lookupPad]; rfl)
  have stores : o.store=padFilled c B := by rw [mem,padByteMem,h.memory,h.dest]
  rw [stores] at resume
  obtain ⟨_,rsp,bx,bp,r12,r13,r14,r15,ctrl⟩ := abi
  refine ⟨_,resume.mono (by change max 1 (Fn.pad_part_0.counts 0).length+(16+1)≤16+(16+1); decide),⟨?_,bx.trans h.bx,bp.trans h.file,
    r12.trans h.n,r13.trans h.buf,r14.trans (congrArg (Value.get 64) h.r14),
    r15.trans (congrArg (Value.get 64) h.r15),df.trans h.df,ctrl.trans h.ctrl⟩⟩
  rw [rsp,h.rsp]; rfl

end ProvableZdr.Llama2c.Musl.Fmt.Print
