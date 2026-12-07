import ProvableZdr.Llama2c.ChatLoop.Output.NewlineSites
import ProvableZdr.Llama2c.ChatLoop.Alloc.Site

namespace ProvableZdr.Llama2c.ChatLoop.Output.Epilogue
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Alloc (sp savedValue)
open Img.Fn.chat
set_option maxRecDepth 16000

/-- Only the six ABI saves and the original return word still need their
    entry values at teardown. The prompt-token count has changed. -/
structure Saved (c : Call) (m : KernelData) : Prop where
  bank : ∀ i : Fin 6, memLoad m (sp c+BitVec.ofNat 64 (2328+8*i.val)) 64=savedValue c i
  ret : memLoad m c.rsp 64=c.ret

theorem fromLocals {c m} (h : Alloc.Locals c m) : Saved c m := ⟨h.saved,h.returnWord⟩

structure Tail (c a : Call) (v : Regs) (m : KernelData) (tokens : BitVec 64) : Prop where
  arg : word a.args 7=tokens
  stack : a.rsp=c.rsp
  ret : a.ret=c.ret
  mem : a.mem=m
  bank : CalleeSavedKept c.args a.args
  df : a.args[22]=v[22]

theorem Tail.returned {c a v m tokens o} (frame : Tail c a v m tokens) (abi : a.Returns o) : c.Returns o := by
  exact ⟨frame.ret ▸ abi.1,frame.stack ▸ abi.2.1,frame.bank.trans abi.2.2⟩

/-- After the trailing newline, pop all six saved registers and transfer
    the token-array pointer to public free using chat's own return address. -/
theorem toFree {c v m tokens} (stack : word v 4=sp c) (controls : savedControls v=savedControls c.args)
    (room : Musl.Fmt.Region m (sp c) 2384) (saves : Saved c m) (array : memLoad m (sp c+8) 64=tokens)
    (st : List (Frame KernelData)) :
    ∃ a, Tail c a v m tokens ∧ ∀ t, Thread.enterFn Img.image "free" a.args a.mem st=some t →
      StepsLe Img.image 9 (Newline.finish v m st) t := by
  have addr : v[4].get 64=sp c := stack
  have read (i : Nat) (fit : i+8≤2384) := room.readAt i 8 fit (by decide)
  have move : ∃ w, (Newline.finish v m st).blockStep Img.image=.ofOption (Thread.enterFn Img.image "free" w m st) ∧
      word w 7=tokens ∧ word w 4=sp c+2376 ∧ CalleeSavedKept c.args w ∧ w[22]=v[22] := by
    simp only [Newline.finish,Thread.blockStep_enter ForwardSite.lookup,b47_eval,addr]
    erw [ite_eq_left (read 8 (by decide)),ite_eq_left (read 2328 (by decide)),ite_eq_left (read 2336 (by decide)),
      ite_eq_left (read 2344 (by decide)),ite_eq_left (read 2352 (by decide)),ite_eq_left (read 2360 (by decide)),
      ite_eq_left (read 2368 (by decide)),Thread.transfer_jump_fn]
    refine ⟨_,rfl,array,rfl,⟨saves.bank 0,saves.bank 1,saves.bank 2,saves.bank 3,saves.bank 4,saves.bank 5,controls⟩,rfl⟩
  obtain ⟨w,step,ptr,rsp,bank,df⟩ := move
  have restored : word w 4=c.rsp := by rw [rsp]; unfold Alloc.sp Alloc.bottom; bv_omega
  refine ⟨⟨w,m⟩,⟨ptr,restored,?_,rfl,bank,df⟩,?_⟩
  · change memLoad m (word w 4) 64=_; rw [restored,saves.ret]
  · intro t entered
    rw [entered] at step
    exact StepsLe.blockAt ForwardSite.lookup step (by decide)

end ProvableZdr.Llama2c.ChatLoop.Output.Epilogue
