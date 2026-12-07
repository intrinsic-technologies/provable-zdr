import ProvableZdr.Llama2c.Musl.Stdio.OpenMode
import ProvableZdr.Llama2c.Musl.Stdio.OpenReady
import LinuxUserProofs.VM.PendingCall

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Request (c : Call) (v : Regs) : Prop where
  number : callNumber v=2
  path : (callArguments v).arg1=word c.args 7
  flags : (callArguments v).arg2=Spec.Llama2c.openFlagsRO
  createMode : (callArguments v).arg3=0o666
  stack : word v 4=slot c (5 : Slot)
  mode : word v 3=OpenEntry.mode c
  r12 : word v 12=2
  r13 : word v 13=0
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

theorem request {c} (h : Room c) (s : List (Frame KernelData)) :
    ∃ t w args, Thread.enterFn image "fopen" c.args c.mem s=some t ∧
      StepsLe image 310 t (fopenBlock 4 Fn.fopen.b4 w (requestMem c) s) ∧
      (fopenBlock 4 Fn.fopen.b4 w (requestMem c) s).blockStep image=
        .kernel args (requestMem c) (.block "fopen" 4 5 s) ∧ Request c args := by
  obtain ⟨t,v,start,path,ax,sp,bx,bp,r12,r14,r15,ctrl⟩ := flags h s
  have look : image.func "fopen"=some (Fn.fopen.ir place_fopen) := lookup false
  have prep : ∃ w, (fopenBlock 3 Fn.fopen.b3 v (requestMem c) s).blockStep image=.next (fopenBlock 4 Fn.fopen.b4 w (requestMem c) s) ∧ Request c w := by
    rw [Thread.blockStep_enter look,Fn.fopen.b3_eval]
    unfold word at ax r12 bp
    rw [ax,r12,bp]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func look,Fn.fopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨by change (2 : BitVec 64) &&& 0xffffffff=2; decide,rfl,rfl,rfl,sp,bx,r12,rfl,r14,r15,ctrl⟩⟩
  obtain ⟨w,go,req⟩ := prep
  refine ⟨t,w,w,start,path.trans (StepsLe.blockAt look go (by decide : max 1 (Fn.fopen.counts 3).length≤7)),?_,req⟩
  rw [Thread.blockStep_enter look,Fn.fopen.b4_eval,Thread.transfer_call_sys]
  congr 1
  change w.select (RegMap.args (entryMap (Fn.fopen.live 4)) 55)=w
  have id : ∀ j : Fin Reg.count, (RegMap.args (entryMap (Fn.fopen.live 4)) 55)[j]=j := by decide +kernel
  apply Vector.ext; intro i hi
  simp only [Values.getElem_select]
  exact congrArg (fun j : Fin Reg.count => w[j]) (id ⟨i,hi⟩)

theorem Request.argsOk {c v} (h : Request c v) : Spec.Llama2c.ttyArgsOk (callNumber v).toNat (callArguments v)=true := by
  rw [h.number]; change ((callArguments v).arg2 == Spec.Llama2c.openFlagsRO)=true; rw [h.flags]; decide

theorem pathOk {s : KernelState} {space ptr token} (sel : s.external.currentSpace?=some space)
    (h : OpenLookup.PathWord space s.external.backing ptr token) : Spec.Llama2c.OpenPathOk s ptr := by
  have valid (i : Nat) (hi : i<8) : AddressSpace.isUserAddress (ptr.toNat+i)=true := by
    apply decide_eq_true; have low := h.low; omega
  have zero := valid 0 (by decide); simp only [Nat.add_zero] at zero
  have two : AddressSpace.isUserAddress (ptr.toNat+1+1)=true := valid 2 (by decide)
  refine ⟨space,sel,?_⟩
  rw [AddressSpace.readPrefix,ite_eq_right (by simp [zero]),h.slash,
    AddressSpace.readPrefix,ite_eq_right (by simp [valid 1 (by decide)]),h.name,AddressSpace.readPrefix]
  simp only [two,Bool.not_true,Bool.false_eq_true,↓reduceIte,h.nul,AddressSpace.readPrefix]
  cases token
  · left; decide +kernel
  · right; decide +kernel

end ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
