import ProvableZdr.Llama2c.Img.Evals431
import ProvableZdr.Llama2c.Img.Evals432
import ProvableZdr.Llama2c.Musl.Stdio.FileAccess
import ProvableZdr.Llama2c.Musl.Stdio.Inv
import ProvableZdr.Llama2c.Musl.Stdio.KernelStep
import LinuxUserProofs.VM.UserMemory

namespace ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
theorem placed : image.entry "__stdout_write"=some ⟨Fn.__stdout_write.fn,place___stdout_write⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdout_write.fn,place___stdout_write⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdout_write")) rfl

theorem lookup : image.func "__stdout_write"=some (Fn.__stdout_write.ir place___stdout_write) :=
  Image.func_of_entry placed

theorem syscallSite : SysCall image "__stdout_write" (Fn.__stdout_write.ir place___stdout_write) 2 3 :=
  ⟨lookup,⟨rfl,_,rfl,rfl⟩,0x40f13a,Image.blockAddr_of_entry placed 2,Image.blockAddr_of_entry placed 3⟩

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__stdout_write",b,0,⟨v,body place___stdout_write,m⟩,s⟩

def installed (c : Call) := memStore c.mem (word c.args 7+72) (0x40efff : Ptr)

structure Saved (c : Call) (v : Regs) : Prop where
  file : word v 8=word c.args 7
  source : word v 9=word c.args 6
  count : word v 10=word c.args 2
  stack : word v 4=c.rsp-24
  abi : CalleeSavedKept c.args v

private theorem clearSetvbuf {k p} (h : FileRep k p .stdout) : memLoad k p 8 &&& 64=0 := by
  have flags : memLoad k p 32 &&& ~~~48=5 := by simpa [field,FileKind.baseFlags] using h.flags
  have bit := congrArg (fun f : BitVec 32 => f.getLsbD 6) flags
  rw [BitVec.getLsbD_and] at bit
  change (BitVec.getLsbD (memLoad k p 32) 6 && true)=false at bit
  simp only [Bool.and_true] at bit
  have low : (memLoad k p 32).extractLsb' 0 8=memLoad k p 8 := by
    simpa using LinuxUserProofs.VM.extractLsb'_memLoad k p (n:=32) 0 8 (by decide) (by decide) (by decide)
  change memLoad k p 8 &&& BitVec.twoPow 8 6=0
  rw [←low,BitVec.and_twoPow]
  rw [BitVec.getLsbD_eq_getElem (h:=by decide)] at bit
  simp [bit]

/-- The flag byte and descriptor are read after the callback pointer has
been replaced. Injectivity on the FILE keeps both fields across that store. -/
theorem request (c : Call) (rep : FileRep c.mem (word c.args 7) .stdout) (access : FileAccess c.mem (word c.args 7))
    (s : List (Frame KernelData)) :
    ∃ t v regs, Thread.enterFn image "__stdout_write" c.args c.mem s=some t ∧
      StepsLe image 12 t (block 2 Fn.__stdout_write.b2 v (installed c) s) ∧
      (block 2 Fn.__stdout_write.b2 v (installed c) s).blockStep image=
        .kernel regs (installed c) (.block "__stdout_write" 2 3 s) ∧ Saved c regs ∧
      callNumber regs=16 ∧ (callArguments regs).arg1=1 ∧ (callArguments regs).arg2=0x5413 ∧
      (callArguments regs).arg3=c.rsp-16 ∧ Spec.Llama2c.ttyArgsOk 16 (callArguments regs)=true := by
  let p := word c.args 7
  let t := block 0 Fn.__stdout_write.b0 c.args c.mem s
  have entry : Thread.enterFn image "__stdout_write" c.args c.mem s=some t := by rw [Thread.enterFn_of_func lookup]; rfl
  have write : Writable code c.mem (p+72) 8 := access.writeAt 72 8 (by decide) (by decide)
  have frame := KeptBytes.store c.mem (p+72) (0x40efff : Ptr)
  have read : Readable c.mem p 1 := by simpa using access.readAt 0 1 (by decide) (by decide)
  have apart : Apart c.mem p 1 (p+72) 8 := by
    simpa using access.apartAt 0 1 72 8 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have flag := memLoad_memStore_apart_kernel (n:=8) c.mem (0x40efff : Ptr) read.1 apart
  have mask : memLoad (installed c) p 8 &&& 64=0 := by rw [installed,flag]; exact clearSetvbuf rep
  have first : ∃ w, t.blockStep image=.next (block 1 Fn.__stdout_write.b1 w (installed c) s) ∧
      Saved c w ∧ word w 7=p := by
    rw [Thread.blockStep_enter lookup,Fn.__stdout_write.b0_eval]
    dsimp only
    simp only [image_code,readable_memStore_iff]
    erw [ite_eq_left write,ite_eq_left read]
    have test : (memLoad (memStore c.mem (Value.get 64 c.args[7]+72)
        (place___stdout_write.pc Fn.__stdout_write.code 0+7+(place___stdout_write.rel32 Fn.__stdout_write.code 0).signExtend 64))
        (Value.get 64 c.args[7]) 8 &&& 64)=0 := mask
    rw [test]
    simp only [testFlags,Option.getD_some,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdout_write.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,CalleeSavedKept.refl _⟩,rfl⟩
  obtain ⟨w,first,saved,file⟩ := first
  have fdRead : Readable (installed c) (p+120) 4 := frame.readable (access.readAt 120 4 (by decide) (by decide))
  have fdVal : memLoad (installed c) (p+120) 32=1 := by
    have dis := access.apartAt 120 4 72 8 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
    exact (memLoad_memStore_apart_kernel c.mem _ (access.readAt 120 4 (by decide) (by decide)).1 dis).trans rep.descriptor
  have second : ∃ v, (block 1 Fn.__stdout_write.b1 w (installed c) s).blockStep image=
      .next (block 2 Fn.__stdout_write.b2 v (installed c) s) ∧ Saved c v ∧
      word v 0=16 ∧ word v 7=1 ∧ word v 6=0x5413 ∧ word v 2=c.rsp-16 := by
    rw [Thread.blockStep_enter lookup,Fn.__stdout_write.b1_eval]
    unfold word at file
    simp only [file,fdRead,fdVal,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.__stdout_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    refine ⟨⟨saved.file,saved.source,saved.count,saved.stack,saved.abi⟩,rfl,rfl,rfl,?_⟩
    change word w 4+8=c.rsp-16
    rw [saved.stack]; bv_omega
  obtain ⟨v,second,saved,nr,fd,command,buf⟩ := second
  refine ⟨t,v,?_,entry,(StepsLe.blockAt lookup first (by decide : max 1 (Fn.__stdout_write.counts 0).length≤8)).trans
    (StepsLe.blockAt lookup second (by decide : max 1 (Fn.__stdout_write.counts 1).length≤4)),?site,?_⟩
  case site => rw [Thread.blockStep_enter lookup,Fn.__stdout_write.b2_eval,Thread.transfer_call_sys]
  refine ⟨⟨saved.file,saved.source,saved.count,saved.stack,saved.abi⟩,?_,fd,command,buf,?_⟩
  · change word v 0 &&& 0xffffffff=16; rw [nr]; decide
  · change ((word v 7==1) && (word v 6==0x5413))=true
    rw [fd,command]; decide

end ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
