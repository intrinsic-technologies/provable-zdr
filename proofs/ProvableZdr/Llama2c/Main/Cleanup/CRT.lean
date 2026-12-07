import ProvableZdr.Llama2c.Main.Cleanup.ReturnSlot
import ProvableZdr.Llama2c.Img.Evals146
import LinuxUserProofs.VM.BlockTactics

namespace ProvableZdr.Llama2c.Main.Cleanup.CRT

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition

abbrev returnPC : BitVec 64 := 0x405efa

theorem callerFn : Img.image.func "libc_start_main_stage2" =
    some (Img.Fn.libc_start_main_stage2.ir Img.place_libc_start_main_stage2) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (i:=32) rfl

theorem exitFn : Img.image.func "exit" = some (Img.Fn.exit.ir Img.place_exit) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (i:=1) rfl

noncomputable def before (v : Regs) (m : KernelData) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"libc_start_main_stage2",2,0,⟨v,Img.Fn.libc_start_main_stage2.b2 Img.place_libc_start_main_stage2,m⟩,stack⟩

def frames (stack : List (Frame KernelData)) : List (Frame KernelData) :=
  .call "libc_start_main_stage2" 3 (some ⟨64,returnPC⟩) :: stack

noncomputable def after (c : Call) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"exit",0,0,⟨c.args,Img.Fn.exit.b0 Img.place_exit,c.mem⟩,frames stack⟩

/-- Move main's zero to EDI and call the linked exit. The actual hardware
push replaces main's incoming return word. All six saved registers survive,
which the physical exit cut compares to their values at main entry. -/
theorem counted (v : Regs) (m : KernelData) (stack : List (Frame KernelData))
    (zero : word v 0 = 0) (slot : Writable Img.image.code m (word v 4-8) 8) :
    ∃ c, word c.args 7 = 0 ∧ c.rsp = word v 4-8 ∧
      c.mem = memStore m (word v 4-8) returnPC ∧ c.ret = returnPC ∧
      CalleeSavedKept v c.args ∧ c.args[22] = v[22] ∧
      StepsN Img.image 2 (before v m stack) (after c stack) ∧
      Thread.pc Img.image (after c stack) = some Cut.exit.pc := by
  have pc : Img.place_libc_start_main_stage2.pc Img.Fn.libc_start_main_stage2.code 17 = returnPC := by decide +kernel
  obtain ⟨a,step,status,sp,keep,df⟩ : ∃ a : Regs,
      (before v m stack).blockStep Img.image = .ofOption
        (Thread.enterFn Img.image "exit" a (memStore m (word v 4-8) returnPC) (frames stack)) ∧
      word a 7 = 0 ∧ word a 4 = word v 4-8 ∧ CalleeSavedKept v a ∧ a[22] = v[22] := by
    unfold word at zero slot
    unfold before frames
    rw [Thread.blockStep_enter callerFn,Img.Fn.libc_start_main_stage2.b2_eval,ite_eq_left slot,pc,Thread.transfer_call_fn,zero]
    exact ⟨_,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  let c : Call := ⟨a,memStore m (word v 4-8) returnPC⟩
  have ret : c.ret = returnPC := by
    change memLoad _ (word a 4) 64 = _
    rw [sp]
    exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ slot
  have linked : Thread.enterFn Img.image "exit" c.args c.mem (frames stack) = some (after c stack) := by
    rw [Thread.enterFn_of_func exitFn,Thread.enter_of_func exitFn]
    rfl
  change (before v m stack).blockStep Img.image = .ofOption (Thread.enterFn _ _ c.args c.mem _) at step
  rw [linked] at step
  refine ⟨c,status,sp,rfl,ret,keep,df,StepsN.of_blockStep (F:=Img.Fn.libc_start_main_stage2.ir Img.place_libc_start_main_stage2) callerFn step,?_⟩
  rw [Thread.pc_entry _ _ rfl]
  exact Image.ofList_blockAddr (code:=Img.code) Img.namesNodup (i:=1) rfl 0

theorem enterExit (v : Regs) (m : KernelData) (stack : List (Frame KernelData))
    (zero : word v 0 = 0) (slot : Writable Img.image.code m (word v 4-8) 8) :
    ∃ c, word c.args 7 = 0 ∧ c.rsp = word v 4-8 ∧
      c.mem = memStore m (word v 4-8) returnPC ∧ c.ret = returnPC ∧
      CalleeSavedKept v c.args ∧ c.args[22] = v[22] ∧
      StepsLe Img.image 2 (before v m stack) (after c stack) ∧
      Thread.pc Img.image (after c stack) = some Cut.exit.pc := by
  obtain ⟨c,status,sp,mem,ret,keep,df,steps,pc⟩ := counted v m stack zero slot
  exact ⟨c,status,sp,mem,ret,keep,df,⟨2,Nat.le_refl _,steps⟩,pc⟩

/-- Main's reached frame supplies the hardware push above its saved-register
window when CRT calls exit. -/
theorem reached {l s} (h : Resources l s (reg s .rsp-976)) (zero : reg s .rax = 0) :
    let v := argsOf (Machine.ThreadContext.capture s)
    ∃ c, word c.args 7 = 0 ∧ c.rsp = reg s .rsp-8 ∧
      c.mem = memStore s.external (reg s .rsp-8) returnPC ∧ c.ret = returnPC ∧
      CalleeSavedKept v c.args ∧ c.args[22] = v[22] ∧
      StepsLe Img.image 2 (before v s.external []) (after c []) ∧ Thread.pc Img.image (after c []) = some Cut.exit.pc := by
  intro v
  have sp : word v 4 = reg s .rsp := by unfold word v; rw [argsOf_get]; rfl
  have rv : word v 0 = reg s .rax := by unfold word v; rw [argsOf_get]; rfl
  have slot := h.returnSlot
  rw [show reg s .rsp-976+968 = reg s .rsp-8 by bv_omega] at slot
  simpa only [sp] using enterExit v s.external [] (rv.trans zero) (sp ▸ slot)

end ProvableZdr.Llama2c.Main.Cleanup.CRT
