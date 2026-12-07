import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputResume

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

theorem PayloadSite.rebase {v u m B next f p n a d} (h : PayloadSite v m B next f p n a d)
    (df : v[22]=u[22]) (ctrl : savedControls v=savedControls u) : PayloadSite u m B next f p n a d :=
  { h with df := h.df.trans df, ctrl := h.ctrl.trans ctrl }

/-- Strings and nonzero integers take the final data site directly after
the prefix writer. The caller describes the fields and bytes it preserved. -/
theorem afterPrefixData {v m B next f p n a d} {mid : CFG.Output Value KernelData Reg.count}
    (site : PrefixSite v m B next f p n a d) (abi : d.Returns mid) (footer : PrefixFooter mid.store B n a)
    (plain : a.pad=false) (dir : mid.values[22]=v[22]) (data : PayloadInput mid.store B f p a) :
    ∃ child, PayloadSite v mid.store B next f p n a child ∧ ∀ t,
      Thread.enterFn image "__fwritex" child.args child.mem [OutputSite.data_.frame]=some t →
      StepsLe image 80 (block 539 Fn.printf_core.b539 mid.values mid.store) t := by
  obtain ⟨w,mem,path,eq,regs,_,df,ctrl⟩ := prefixReturn site abi footer
  subst mem
  simp only [plain,Bool.false_eq_true,↓reduceIte] at path
  obtain ⟨d,child,tail_⟩ := payloadSite regs data
  exact ⟨d,child.rebase (df.trans dir) ctrl,fun t ent => path.trans (tail_ t ent)⟩

structure PadSite (v : Regs) (m : KernelData) (B next f p : BitVec 64) (n : Nat) (a : OutputPlan) (d : Call) : Prop where
  memory : d.mem=corePadLink m B n
  sp : d.rsp=B-8#64
  ret : d.ret=corePadPC
  file : word d.args 7=f
  byte : word d.args 6=48
  one : word d.args 2=1
  zero : word d.args 1=0
  cursor : word d.args 3=next
  bp : word d.args 5=B+320#64
  flags : word d.args 13=0
  src : word d.args 14=p
  count : word d.args 15=u64 a.count
  df : d.args[22]=v[22]
  ctrl : savedControls d.args=savedControls v

theorem afterPrefixPad {v m B next f p n a d} {mid : CFG.Output Value KernelData Reg.count}
    (site : PrefixSite v m B next f p n a d) (abi : d.Returns mid) (footer : PrefixFooter mid.store B n a)
    (pad : a.pad=true) (dir : mid.values[22]=v[22]) (file : memLoad mid.store (B+144#64) 64=f)
    (push : Writable code mid.store (B-8#64) 8) :
    ∃ child, PadSite v mid.store B next f p n a child ∧ ∀ t,
      Thread.enterFn image "pad.part.0" child.args child.mem [corePadFrame]=some t →
      StepsLe image 64 (block 539 Fn.printf_core.b539 mid.values mid.store) t := by
  obtain ⟨w,mem,path,eq,regs,z,df,ctrl⟩ := prefixReturn site abi footer
  subst mem
  have len := footer.zero pad
  have one := footer.precision
  simp only [pad,↓reduceIte] at path one
  have empty := regs.length
  rw [len] at empty z
  obtain ⟨child,memory,stack,pc,fptr,char,n1,n0,bx,bp,_,rf,src,sum,dFlag,ctl,edge⟩ :=
    padCall footer.fr regs.sp regs.bp regs.count empty z one file push []
  refine ⟨child,⟨memory,stack,pc,fptr,char,n1,n0,(congrArg (Value.get 64) bx).trans regs.cursor,
    (congrArg (Value.get 64) bp).trans regs.bp,(congrArg (Value.get 64) rf).trans regs.flags,
    (congrArg (Value.get 64) src).trans regs.source,(congrArg (Value.get 64) sum).trans regs.total,
    (dFlag.trans df).trans dir,ctl.trans ctrl⟩,?_⟩
  intro t ent; rw [ent] at edge
  exact path.trans (StepsLe.blockAt lookupCore edge (by decide : max 1 (Fn.printf_core.counts 545).length≤16))

theorem corePadResume {d : Call} {o : CFG.Output Value KernelData Reg.count} (abi : d.Returns o)
    (pc : d.ret=corePadPC) (s : List (Frame KernelData)) :
    Thread.ret image (corePadFrame::s) o=.next (coreAt 546 Fn.printf_core.b546 o.values o.store s) := by
  have tag := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  unfold corePadFrame
  rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookupCore]; rfl

theorem afterPadData {v m B next f p n a d} {mid : CFG.Output Value KernelData Reg.count}
    (site : PadSite v m B next f p n a d) (abi : d.Returns mid) (dir : mid.values[22]=v[22])
    (data : PayloadInput mid.store B f p a) (empty : a.payload.length=0)
    (count : memLoad mid.store (B+96#64) 32=u32 n) (zero : memLoad mid.store (B+128#64) 64=0) (fit : n≤intMax) :
    ∃ child, PayloadSite v mid.store B next f p n a child ∧ ∀ t,
      Thread.enterFn image "__fwritex" child.args child.mem [OutputSite.data_.frame]=some t →
      StepsLe image 48 (block 546 Fn.printf_core.b546 mid.values mid.store) t := by
  obtain ⟨_,sp,bx,bp,_,flags,src,total,ctrl⟩ := abi
  have rbp := bp.trans site.bp
  have rsp : word mid.values 4=B := by rw [sp,site.sp]; bv_omega
  obtain ⟨w,mem,start,r,eq,cnt,len⟩ := padContinuation data.fr rbp count zero fit
  subst mem
  have regs : PayloadRegs w B next p n a := ⟨(congrArg (Value.get 64) r.loop.sp).trans rsp,
    (congrArg (Value.get 64) r.loop.bp).trans rbp,(congrArg (Value.get 64) r.cursor).trans (bx.trans site.cursor),
    cnt,empty ▸ len,(congrArg (Value.get 64) r.flags).trans (flags.trans site.flags),
    (congrArg (Value.get 64) r.payload).trans (src.trans site.src),(congrArg (Value.get 64) r.total).trans (total.trans site.count)⟩
  obtain ⟨child,end_,path⟩ := payloadSite regs data
  exact ⟨child,end_.rebase (r.loop.df.trans dir) ((r.loop.ctrl.trans ctrl).trans site.ctrl),fun t ent => start.trans (path t ent)⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
