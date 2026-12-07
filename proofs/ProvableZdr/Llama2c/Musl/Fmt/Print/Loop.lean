import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputResume
import ProvableZdr.Llama2c.Musl.Fmt.Print.LiteralSite
import ProvableZdr.Llama2c.Musl.Fmt.Print.LabelExit

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

theorem loopStart (c : Call) {B} (room : Region c.mem B 336) (sp : c.rsp=B+328#64) :
    Walk 24 (block 0 Fn.printf_core.b0 c.args c.mem) 14 Fn.printf_core.b14
      (fun v m => HeadRegs v B (word c.args 6) 0 0 ∧ SavedFrame c B m ∧
        v[22]=c.args[22] ∧ savedControls v=savedControls c.args ∧ KeptBytes c.mem m [(B,328)] ∧
        memLoad m (B+144#64) 64=word c.args 7 ∧ memLoad m (B+120#64) 64=word c.args 2) := by
  obtain ⟨v,m,path,fr,bp,ptr,count,prev,df,ctrl,rsp,ap⟩ := coreEntryWithArgs c B room sp
  exact ⟨v,m,path,⟨rsp,bp,ptr,count,prev⟩,fr.savedFrame,df,ctrl,fr.kept,fr.file,ap⟩

theorem loopFinish {c v m B p n prev} (regs : HeadRegs v B p n prev) (fr : SavedFrame c B m) (ret : c.Returnable)
    (file : memLoad m (B+144#64) 64≠0#64) (fit : n+prev≤intMax) (rd : Readable m p 1)
    (nul : memLoad m p 8=0) (ctrl : savedControls v=savedControls c.args) :
    Runs 108 (block 14 Fn.printf_core.b14 v m) (fun o => c.Returns o ∧ o.store=m ∧
      word o.values 0=u64 (n+prev) ∧ o.values[22]=v[22]) := by
  obtain ⟨a,ma,e₁,ra,ha,cnt,past,ptr,_⟩ := emitHead regs.count regs.previous regs.cursor fit (m:=m)
  subst ma
  obtain ⟨b,mb,e₂,rb,hb,ax⟩ := emitEnd cnt past ptr fit rd nul
  subst mb
  have r := ra.trans rb
  obtain ⟨o,path,abi,mem,out,df⟩ := emitReturn fr ret file fit ((congrArg (Value.get 64) r.bp).trans regs.bp)
    ax (r.ctrl.trans ctrl)
  exact ⟨o,((e₁.trans e₂).exec path).mono (by decide),abi,mem,out,df.trans r.df⟩

structure LiteralFooter (m : KernelData) (B : BitVec 64) (n : Nat) : Prop where
  fr : Region m B 336
  count : memLoad m (B+136#64) 32=u32 n
  fit : n≤intMax

structure BeforeDirective (v : Regs) (B p : BitVec 64) (n : Nat) : Prop where
  sp : word v 4=B
  bp : word v 5=B+320#64
  cursor : word v 3=p
  empty : word v 12=0
  count : word v 8=u64 n

theorem literalNext {v m B p f n lit d} (site : LiteralSite v m B p f n lit d)
    {mid : CFG.Output Value KernelData Reg.count} (abi : d.Returns mid)
    (h : LiteralFooter mid.store B n) (nonempty : 0<lit.length) (fits : lit.length≤intMax) :
    Walk 48 (block 19 Fn.printf_core.b19 mid.values mid.store) 14 Fn.printf_core.b14
      (fun w m' => m'=mid.store ∧ HeadRegs w B (p+u64 lit.length) n lit.length ∧
        w[22]=mid.values[22] ∧ savedControls w=savedControls v) := by
  obtain ⟨_,stack,bx,bp,r12,_,_,r15,ctrl⟩ := abi
  have rbp := bp.trans site.bp
  have sp : word mid.values 4=B := by rw [stack,site.sp]; bv_omega
  obtain ⟨a,ma,e₁,ra,ha,count,_,cursor,len,past⟩ := literalReload rbp (h.fr.rdL rfl (by decide)) h.count h.fit
  subst ma
  obtain ⟨b,mb,e₂,rb,hb,bc,bp',ptr⟩ :=
    literalAdvance ((congrArg (Value.get 64) len).trans (r12.trans site.r12)) nonempty fits (m:=mid.store)
  have r := ra.trans rb
  exact ⟨b,mb,e₁.trans e₂,hb,⟨(congrArg (Value.get 64) r.sp).trans sp,(congrArg (Value.get 64) r.bp).trans rbp,
    ptr.trans ((congrArg (Value.get 64) cursor).trans (bx.trans site.cursor)),(congrArg (Value.get 64) bc).trans count,
    (congrArg (Value.get 64) (bp'.trans past)).trans (r15.trans site.r15)⟩,r.df,(r.ctrl.trans ctrl).trans site.ctrl⟩

theorem emptyNext {v m B p f n d} (site : LiteralSite v m B p f n [] d)
    {mid : CFG.Output Value KernelData Reg.count} (abi : d.Returns mid) (h : LiteralFooter mid.store B n) :
    Walk 32 (block 19 Fn.printf_core.b19 mid.values mid.store) 20 Fn.printf_core.b20
      (fun w m' => m'=mid.store ∧ BeforeDirective w B p n ∧ w[22]=mid.values[22] ∧ savedControls w=savedControls v) := by
  obtain ⟨_,stack,bx,bp,r12,_,_,_,ctrl⟩ := abi
  have rbp := bp.trans site.bp
  have sp : word mid.values 4=B := by rw [stack,site.sp]; bv_omega
  obtain ⟨a,ma,e₁,ra,ha,count,_,cursor,len,_⟩ := literalReload rbp (h.fr.rdL rfl (by decide)) h.count h.fit
  subst ma
  have zero : word a 12=0 := (congrArg (Value.get 64) len).trans (r12.trans site.r12)
  obtain ⟨b,mb,e₂,rb,hb,bc,bx',bl,_⟩ := literalDirective (m:=mid.store) zero
  have r := ra.trans rb
  refine ⟨b,mb,e₁.trans e₂,hb,⟨(congrArg (Value.get 64) r.sp).trans sp,(congrArg (Value.get 64) r.bp).trans rbp,
    ?_,(congrArg (Value.get 64) bl).trans zero,(congrArg (Value.get 64) bc).trans count⟩,r.df,(r.ctrl.trans ctrl).trans site.ctrl⟩
  simpa [u64,word] using ((congrArg (Value.get 64) (bx'.trans cursor)).trans (bx.trans site.cursor))

end ProvableZdr.Llama2c.Musl.Fmt.Print
