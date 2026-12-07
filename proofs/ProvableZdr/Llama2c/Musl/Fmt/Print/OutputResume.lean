import ProvableZdr.Llama2c.Musl.Fmt.Print.PayloadSite
import ProvableZdr.Llama2c.Musl.Fmt.Print.CorePad

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

structure PrefixFooter (m : KernelData) (B : BitVec 64) (n : Nat) (a : OutputPlan) : Prop where
  fr : Region m B 336
  count : memLoad m (B+56#64) 32=u32 n
  width : memLoad m (B+96#64) 32=0
  length : memLoad m (B+128#64) 64=u64 a.payload.length
  precision : memLoad m (B+136#64) 32=if a.pad then 1#32 else u32 a.payload.length
  zero : a.pad=true → a.payload.length=0
  fit : n≤intMax

theorem prefixReturn {v m B next f p n a d} {mid : CFG.Output Value KernelData Reg.count}
    (site : PrefixSite v m B next f p n a d) (abi : d.Returns mid) (h : PrefixFooter mid.store B n a) :
    Walk 48 (block 539 Fn.printf_core.b539 mid.values mid.store) (if a.pad then 545 else 547)
      (if a.pad then Fn.printf_core.b545 else Fn.printf_core.b547)
      (fun w m' => m'=mid.store ∧ PayloadRegs w B next p n a ∧
        w[1].get 64=(u32 a.payload.length).setWidth 64 ∧ w[22]=mid.values[22] ∧
        savedControls w=savedControls v) := by
  obtain ⟨_,stack,bx,bp,_,flags,src,total,ctrl⟩ := abi
  have rbp := bp.trans site.bp
  obtain ⟨r,k,e₁,kr,er,count,len,width⟩ := prefixReload h.fr rbp h.length h.width h.count h.fit (flags.trans site.flags)
  subst k
  obtain ⟨w,k,e₂,kw,ew,wc,wl,_,cx⟩ := paddingChoice h.fr ((congrArg (Value.get 64) kr.loop.bp).trans rbp)
    len a.pad h.zero h.precision
  subst k
  have keep := kr.loop.trans kw.loop
  have sp : word mid.values 4=B := by rw [stack,site.sp]; bv_omega
  refine ⟨w,_,e₁.trans e₂,rfl,⟨(congrArg (Value.get 64) keep.sp).trans sp,(congrArg (Value.get 64) keep.bp).trans rbp,
    (congrArg (Value.get 64) (kw.cursor.trans kr.cursor)).trans (bx.trans site.cursor),
    (congrArg (Value.get 64) wc).trans count,(congrArg (Value.get 64) wl).trans len,
    (congrArg (Value.get 64) (kw.flags.trans kr.flags)).trans (flags.trans site.flags),
    (congrArg (Value.get 64) (kw.payload.trans kr.payload)).trans (src.trans site.payload),
    (congrArg (Value.get 64) (kw.total.trans kr.total)).trans (total.trans site.total)⟩,
    cx,keep.df,(keep.ctrl.trans ctrl).trans site.ctrl⟩

structure HeadRegs (v : Regs) (B p : BitVec 64) (n prev : Nat) : Prop where
  stack : word v 4=B
  bp : word v 5=B+320#64
  cursor : word v 14=p
  count : word v 8=u64 n
  previous : word v 15=u64 prev

theorem payloadNext {v m B next f p n a d} {mid : CFG.Output Value KernelData Reg.count}
    (site : PayloadSite v m B next f p n a d) (abi : d.Returns mid) (fr : Region mid.store B 336)
    (saved : memLoad mid.store (B+136#64) 32=u32 n) (fit : n≤intMax) :
    Walk 48 (block 553 Fn.printf_core.b553 mid.values mid.store) 14 Fn.printf_core.b14
      (fun w m' => m'=mid.store ∧ HeadRegs w B next n a.count ∧
        w[22]=mid.values[22] ∧ savedControls w=savedControls v) := by
  obtain ⟨_,stack,bx,bp,_,flags,_,total,ctrl⟩ := abi
  have rbp := bp.trans site.bp
  have sp : word mid.values 4=B := by rw [stack,site.sp]; bv_omega
  obtain ⟨w,k,e,r,eq,cnt,prev,ptr⟩ := payloadReturn fr rbp saved fit (flags.trans site.flags)
  exact ⟨w,k,e,eq,⟨(congrArg (Value.get 64) r.sp).trans sp,(congrArg (Value.get 64) r.bp).trans rbp,
    ptr.trans (bx.trans site.cursor),cnt,(congrArg (Value.get 64) prev).trans (total.trans site.total)⟩,
    r.df,(r.ctrl.trans ctrl).trans site.ctrl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
