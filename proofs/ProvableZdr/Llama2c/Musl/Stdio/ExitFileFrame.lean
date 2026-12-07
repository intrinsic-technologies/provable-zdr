import ProvableZdr.Llama2c.Musl.Stdio.ExitFileEmpty
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileWriter
import ProvableZdr.Llama2c.Musl.Stdio.WriterPrecise

namespace ProvableZdr.Llama2c.Musl.Stdio.ExitFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure PendingRoom (c : Call) (first : Bool) : Prop where
  entry : Room c
  ret : c.Returnable
  stack : StackWords.Room 2 c
  apart : Apart c.mem (childSlot c) 8 (fp c) fileBytes
  dirty : ¬drained c.mem (fp c)
  input : consumed c.mem (fp c)
  target : field c.mem (fp c) 72 64=link (WriterCase.name first)
  callback : ∀ v inner, Live c v → WriterChild c v (pushed c) inner →
    ∃ a : WriterCase.Activation first, WriterCase.caller first a=inner ∧ WriterCase.ready first a
  saved : ∀ v a, Live c v → WriterChild c v (pushed c) (WriterCase.caller first a) →
    ∀ i : Fin 3, i.val≤1 → WriterCase.Away first a (slot c i) 8
  cursors : ∀ v a, Live c v → WriterChild c v (pushed c) (WriterCase.caller first a) →
    ∀ off∈[8,16], WriterCase.PreciseAway first a (fp c+BitVec.ofNat 64 off) 8

theorem WriterChild.guard {c v m inner} (child : WriterChild c v m inner) (wr : Writable code m (childSlot c) 8) : inner.ret=writePC := by
  unfold Call.ret; rw [child.memory,child.stack]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr

theorem WriterChild.live {c v m inner o} (child : WriterChild c v m inner) (r : Live c v) (abi : inner.Returns o) : Live c o.values := by
  have k := child.saved.trans abi.2.2
  refine ⟨?_,k.1.trans r.pointer,k.2.1.trans r.bp,k.2.2.1.trans r.r12,k.2.2.2.1.trans r.r13,
    k.2.2.2.2.1.trans r.r14,k.2.2.2.2.2.1.trans r.r15,k.2.2.2.2.2.2.trans r.ctrl⟩
  rw [abi.2.1,child.stack]; unfold childSlot; bv_omega

theorem WriterChild.retStep {c v m inner o} (h : WriterChild c v m inner) (wr : Writable code m (childSlot c) 8)
    (ret : inner.Returns o) (s : List (Frame KernelData)) :
    Thread.ret image (writeFrames s) o=.next (block 4 Fn.close_file.b4 o.values o.store s) := by
  have accept : Frame.accepts (some ⟨64,writePC⟩) o.tag=true := by rw [ret.1,h.guard wr]; decide
  rw [Thread.ret_call_of_accepts accept,Thread.enter_of_func lookup]; rfl

theorem PendingRoom.afterWriter {c first v a mid rs} (h : PendingRoom c first) (live : Live c v)
    (child : WriterChild c v (pushed c) (WriterCase.caller first a)) (ready : WriterCase.ready first a)
    (body : WriterCase.post first a mid rs) : Footer c mid.store ∧ Memory.space mid.store=Memory.space c.mem ∧ consumed mid.store (fp c) := by
  have keep := WriterCase.keeps ready body
  have link : KeptBytes (pushed c) (WriterCase.caller first a).mem [(childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ writePC
  have view := (pushFrame c).space
  have each (i : Fin 3) (hi : i.val≤1) : Readable mid.store (slot c i) 8 ∧ memLoad mid.store (slot c i) 64=memLoad (pushed c) (slot c i) 64 := by
    have rd := (pushFrame c).readable (h.stack.read i)
    refine ⟨⟨rd.1,Accessible.of_space' (keep.1.trans link.space) rd.2⟩,(keep.2 _ 64 rd.1 (h.saved v a live child i hi)).trans ?_⟩
    apply link.load rd.1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' view (h.stack.apart i 2 (by intro e; subst i; contradiction))
  obtain ⟨readBx,bx⟩ := each 1 (by decide)
  obtain ⟨readTag,tag⟩ := each 0 (by decide)
  have old : memLoad (pushed c) c.rsp 64=c.ret :=
    memLoad_memStore_apart_kernel c.mem _ h.ret.1.1 (by simpa [slot] using h.stack.apart 0 1 (by decide))
  have saved : memLoad (pushed c) (c.rsp-8) 64=word c.args 3 := memLoad_memStore_kernel code _ _ (by decide) (by decide) _ h.entry.write
  refine ⟨⟨readBx,bx.trans saved,?_,?_,h.ret.2⟩,keep.1.trans (link.space.trans view),?_⟩
  · simpa [slot] using readTag
  · simpa [slot] using tag.trans (by simpa [slot] using old)
  · have same (off : Nat) (member : off∈[8,16]) : field mid.store (fp c) off 64=field c.mem (fp c) off 64 := by
      have bound : off+8≤fileBytes := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; rcases member with rfl|rfl <;> decide
      have low := (h.entry.access.readAt off 8 bound (by decide)).1
      apply ((WriterCase.preciseLoad ready body).2 _ 64 low (h.cursors _ _ live child _ member)).trans
      apply Eq.trans _ (h.entry.pushedField off 64 bound (by decide))
      apply link.load low
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' view (h.entry.access.apartFrame h.apart off 8 bound (by decide)).symm
    unfold consumed; rw [same 8 (by decide),same 16 (by decide)]; exact h.input

end ProvableZdr.Llama2c.Musl.Stdio.ExitFile
