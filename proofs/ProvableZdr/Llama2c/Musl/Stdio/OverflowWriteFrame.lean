import ProvableZdr.Llama2c.Musl.Stdio.OverflowWindow
import ProvableZdr.Llama2c.Musl.Stdio.OverflowWriter

namespace ProvableZdr.Llama2c.Musl.Stdio.Overflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure WriteRoom (c : Call) (first : Bool) : Prop where
  entry : Entry c
  allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false
  send : flush c
  target : field (setup c) (fp c) 72 64=link (WriterCase.name first)
  callback : ∀ v inner, Live c v → WriterChild c v (setup c) inner →
    ∃ a : WriterCase.Activation first, WriterCase.caller first a=inner ∧ WriterCase.ready first a
  slots : ∀ v (a : WriterCase.Activation first), Live c v → WriterChild c v (setup c) (WriterCase.caller first a) →
    ∀ i : Slot, i.val≤1 → WriterCase.Away first a (slot c i) 8
  byte : ∀ v (a : WriterCase.Activation first), Live c v → WriterChild c v (setup c) (WriterCase.caller first a) →
    WriterCase.Away first a (byteSlot c) 1

theorem WriterChild.guard {c v m inner} (h : WriterChild c v m inner) (wr : Writable code m (childSlot c) 8) : inner.ret=writePC := by
  unfold Call.ret; rw [h.memory,h.stack]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr

theorem WriterChild.resume {c v m inner o} (child : WriterChild c v m inner) (r : Live c v) (abi : inner.Returns o) : Live c o.values := by
  have k := child.saved.trans abi.2.2
  refine ⟨?_,k.1.trans r.file,k.2.1.trans r.bp,k.2.2.1.trans r.r12,k.2.2.2.1.trans r.r13,k.2.2.2.2.1.trans r.r14,
    k.2.2.2.2.2.1.trans r.r15,k.2.2.2.2.2.2.trans r.ctrl⟩
  rw [abi.2.1,child.stack]; unfold childSlot slot; dsimp; bv_omega

theorem WriterChild.byteAtCall {c v inner} (child : WriterChild c v (setup c) inner) (h : Entry c) :
    memLoad inner.mem (word inner.args 6) 8=byte c := by
  rw [child.source,child.memory]
  apply Eq.trans _ h.exitSetup.byteVal
  apply (KeptBytes.store (setup c) (childSlot c) writePC).load h.exitSetup.byteRead.1
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  exact Apart.of_space' (setupFrame c).space (h.slotByte 4 (by decide)).symm

theorem WriteRoom.afterWriter {c first v a mid rs} (h : WriteRoom c first) (live : Live c v)
    (child : WriterChild c v (setup c) (WriterCase.caller first a)) (rd : WriterCase.ready first a)
    (post : WriterCase.post first a mid rs) : ExitFrame c mid.store := by
  have k := WriterCase.keeps rd post
  have geometry := (setupFrame c).space
  have fr : KeptBytes (setup c) (WriterCase.caller first a).mem [(childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ writePC
  have atCall := h.entry.exitSetup.kept fr (by
    intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' geometry (h.entry.room.apart i 4 (by intro eq; subst i; contradiction))) (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' geometry (h.entry.slotByte 4 (by decide)).symm)
  refine ⟨fun i hi => ⟨(atCall.read i hi).1,Accessible.of_space' k.1 (atCall.read i hi).2⟩,?_,atCall.low,
    ⟨atCall.byteRead.1,Accessible.of_space' k.1 atCall.byteRead.2⟩,?_⟩
  · intro i hi; exact (k.2 _ 64 (atCall.read i hi).1 (h.slots _ _ live child i hi)).trans (atCall.word i hi)
  · exact (k.2 _ 8 atCall.byteRead.1 (h.byte _ _ live child)).trans atCall.byteVal

theorem WriterChild.retStep {c v m inner o} (h : WriterChild c v m inner) (wr : Writable code m (childSlot c) 8)
    (abi : inner.Returns o) (s : List (Frame KernelData)) :
    Thread.ret image (writeFrames s) o=.next (block 9 Fn.__overflow.b9 o.values o.store s) := by
  have tag := abi.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) (h.guard wr))
  unfold writeFrames; rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookup]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Overflow
