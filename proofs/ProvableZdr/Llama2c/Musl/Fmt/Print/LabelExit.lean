import ProvableZdr.Llama2c.Musl.Fmt.Print.LabelEntry
import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitExit

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- Memory observations needed after the label's sole writer returns. -/
structure LabelFooter (c : Call) (m : KernelData) : Prop where
  saved : SavedFrame c (coreBase c) m
  file : memLoad m (coreBase c+144#64) 64 ≠ 0
  count : memLoad m (coreBase c+136#64) 32 = 0
  read : Readable m (word c.args 6+11) 1
  nul : memLoad m (word c.args 6+11) 8 = 0

theorem labelFinish {c d : Call} {mid : CFG.Output Value KernelData Reg.count}
    (child : LabelChild c d) (ret : c.Returnable) (abi : d.Returns mid) (f : LabelFooter c mid.store) :
    Runs 124 (block 19 Fn.printf_core.b19 mid.values mid.store) (fun o =>
      c.Returns o ∧ o.store=mid.store ∧ word o.values 0=11) := by
  obtain ⟨_,_,bx,bp,r12,_,_,r15,ctrl⟩ := abi
  have bp₀ := bp.trans child.bp
  have cr := f.saved.region.rdL (a:=136#64) (len:=4) rfl (by decide)
  obtain ⟨a,_,e₁,k₁,rfl,count,_,ka,la,pa⟩ := literalReload (n:=0) bp₀ cr f.count (by decide)
  have len : a[12].get 64=u64 11 := by rw [la]; exact r12.trans child.r12
  obtain ⟨b,_,e₂,k₂,rfl,cb,pb,ptr⟩ := literalAdvance len (by decide) (by decide)
  have p : b[14].get 64=word c.args 6+11 := by change word b 14 = _; rw [ptr]; change a[3].get 64 = _; rw [ka]; exact bx.trans child.cursor
  have prev : b[15].get 64 = u64 11 := by rw [pb,pa]; exact r15.trans child.r15
  have cb' : b[8].get 64 = u64 0 := by rw [cb]; exact count
  obtain ⟨v,_,e₃,k₃,rfl,cv,pv,pt,_⟩ := emitHead cb' prev p (by decide) (m:=mid.store)
  obtain ⟨w,_,e₄,k₄,rfl,cw⟩ := emitEnd cv pv pt (by decide) f.read f.nul
  have keep := ((k₁.trans k₂).trans k₃).trans k₄
  obtain ⟨o,run,abi,mem,ax,_⟩ := emitReturn f.saved ret f.file (n:=11) (by decide)
    (by rw [keep.bp]; exact bp₀) cw ((keep.ctrl.trans ctrl).trans child.ctrl)
  exact ⟨o,(((e₁.trans e₂).trans e₃).trans e₄).exec run,abi,mem,ax⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
