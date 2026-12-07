import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputModel
import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputStart
import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputCalls
import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputRegs
import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveMemory

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

structure PrefixInput (m : KernelData) (B f : BitVec 64) (n : Nat) (a : OutputPlan) : Prop where
  fr : Region m B 336
  push : Writable code m (B-8#64) 8
  limit : memLoad m (B+128#64) 32=u32 (intMax-n)
  total : memLoad m (B+112#64) 32=u32 a.count
  fits : n+a.count≤intMax
  source : memLoad m (B+64#64) 64=signPtr
  sign : chunk m signPtr a.sign.length=a.sign
  signLow : signPtr.toNat+a.sign.length≤Memory.userLimit
  signAway : Away m signPtr a.sign.length (parserWrites B)
  file : memLoad m (B+144#64) 64=f
  read : Readable m f 1
  clear : memLoad m f 8 &&& 32#8=0

structure PrefixSite (v : Regs) (m : KernelData) (B next f p : BitVec 64) (n : Nat) (a : OutputPlan) (d : Call) : Prop where
  memory : d.mem=prefixLink m B n a.payload.length
  sp : d.rsp=B-8#64
  ret : d.ret=OutputSite.prefix_.pc
  source : word d.args 7=signPtr
  length : word d.args 6=u64 a.sign.length
  file : word d.args 2=f
  bytes : chunk d.mem signPtr a.sign.length=a.sign
  bp : word d.args 5=B+320#64
  cursor : word d.args 3=next
  flags : word d.args 13=0
  payload : word d.args 14=p
  total : word d.args 15=u64 a.count
  df : d.args[22]=v[22]
  ctrl : savedControls d.args=savedControls v
  footprint : KeptBytes m d.mem (parserWrites B)

theorem prefixSite {u v m B next f p n a} (regs : OutputRegs u v B next n p a.payload.length a.sign.length)
    (h : PrefixInput m B f n a) :
    ∃ d, PrefixSite u m B next f p n a d ∧ ∀ t,
      Thread.enterFn image "__fwritex" d.args d.mem [OutputSite.prefix_.frame]=some t →
      StepsLe image 80 (block 155 Fn.printf_core.b155 v m) t := by
  obtain ⟨w,m',steps,rw_,eq,wx,wc,ws,wl,ww,wf,wp,wt⟩ := outputStart h.fr regs.bp regs.width regs.flags
    h.total h.limit h.fits h.file h.read h.clear
  subst m'
  have fit : a.sign.length≤intMax := by have := h.fits; unfold OutputPlan.count at this; omega
  have bp := (congrArg (Value.get 64) rw_.bp).trans regs.bp
  obtain ⟨d,child,link,edge⟩ := prefixCall h.fr ((congrArg (Value.get 64) rw_.sp).trans regs.sp) bp
    ((congrArg (Value.get 64) wc).trans regs.count) ((congrArg (Value.get 64) wl).trans regs.payloadLen)
    ((congrArg (Value.get 64) ww).trans regs.width) ((congrArg (Value.get 64) ws).trans regs.prefixLen)
    fit h.source h.file h.push []
  have foot : KeptBytes m d.mem (parserWrites B) := by
    rw [child.memory]
    have scratch : Region m B 328 := by simpa using h.fr.sub 0 328 (by decide) (by decide)
    unfold prefixLink
    apply KeptBytes.trans (W:=[(B,328)]) _ (KeptBytes.store ..)
    kept_chain scratch
  refine ⟨d,⟨child.memory,child.rsp,link,child.source,child.count,child.file,(chunkKept foot h.signLow h.signAway).trans h.sign,
    (congrArg (Value.get 64) child.rbp).trans bp,(congrArg (Value.get 64) (child.rbx.trans wx)).trans regs.cursor,
    (congrArg (Value.get 64) (child.r13.trans wf)).trans regs.flags,
    (congrArg (Value.get 64) (child.r14.trans wp)).trans regs.payload,(congrArg (Value.get 64) child.r15).trans wt,
    (child.df.trans rw_.df).trans regs.df,(child.ctrl.trans rw_.ctrl).trans regs.ctrl,foot⟩,?_⟩
  intro t ent; rw [ent] at edge
  exact steps.trans (StepsLe.blockAt lookupCore edge (by decide : max 1 (Fn.printf_core.counts 538).length≤16))

end ProvableZdr.Llama2c.Musl.Fmt.Print
