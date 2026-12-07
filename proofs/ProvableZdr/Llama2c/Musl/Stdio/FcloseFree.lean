import ProvableZdr.Llama2c.Musl.Stdio.FcloseHead
import ProvableZdr.Llama2c.Musl.Stdio.FcloseHooks
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- fclose keeps RBX, RBP, R12 and its caller's return word throughout free. -/
structure FreeRoom (c : Call) (a : Mallocng.HeapCall) : Prop where
  footer : Fflush.ExitFrame c a.call.mem
  foreign : ∀ i : Fflush.Slot, i.val≤3 → FileHeap.Foreign a.E (slot c i) 8
  kept : ∀ i : Fflush.Slot, i.val≤3 → (slot c i,8)∈a.keep

theorem FreeRoom.after {c a o H'} (h : FreeRoom c a) (old : Mallocng.HeapInv a.E a.call.mem a.H)
    (heap : Mallocng.HeapPost a o H' Mallocng.freeScratch none) : Fflush.ExitFrame c o.store := by
  have saved (i : Fflush.Slot) (hi : i.val≤3) :=
    FileHeap.savedWord old heap (h.foreign i hi) (h.footer.read i hi) (h.kept i hi)
  exact ⟨fun i hi => (saved i hi).1,fun i hi => (saved i hi).2.trans (h.footer.saved i hi),h.footer.low⟩

/-- Resume after the real free(FILE). The heap ghost state loses precisely
the FILE allocation, and the caller receives the previously saved status. -/
theorem afterFree {c m tid v} {a : Mallocng.HeapCall} {mid rs} (h : FreeRoom c a)
    (old : Mallocng.HeapInv a.E a.call.mem a.H) (args : HookArgs .file c m v a.call) (r : Live c v)
    (post : (Mallocng.freeSpec (FileHeap.rule tid)).post a mid rs) :
    ∃ o H', ExecWithin image 6 (block 22 Fn.fclose.b22 mid.values mid.store) o ∧ c.Returns o ∧
      word o.values 0=((word v 5).setWidth 32).setWidth 64 ∧ o.store=mid.store ∧ o.values[3].width=64 ∧ Mallocng.HeapPost a mid H' Mallocng.freeScratch none ∧
      Mallocng.BytesKept a.call.mem o.store H'.allocs ∧ (∀ p n, FileHeap.owns H' o.store p n ↔
        FileHeap.owns a.H a.call.mem p n ∧ p≠fp c) ∧ ∀ e∈rs, FileHeap.rule tid e := by
  obtain ⟨allowed,H',heap,kept,owned⟩ := FileHeap.free_result post
  obtain ⟨reg,bp⟩ := args.back r heap.returns
  have branch : ∃ w, (block 22 Fn.fclose.b22 mid.values mid.store).blockStep image=.next (block 5 Fn.fclose.b5 w mid.store) ∧
      Fflush.Kept c w ∧ word w 5=word v 5 := by
    rw [Thread.blockStep_enter lookup,Fn.fclose.b22_eval]
    exact ⟨_,rfl,⟨reg.sp,reg.r13,reg.r14,reg.r15,reg.ctrl⟩,bp⟩
  obtain ⟨w,path,live,w5⟩ := branch
  obtain ⟨o,done_,ret,result,store,width⟩ := finish live (h.after old heap)
  have arg : word a.call.args 7=fp c := args.arg _ rfl
  rw [arg] at owned
  exact ⟨o,H',(StepsLe.blockAt lookup path (n:=1) (by decide)).exec done_,ret,w5 ▸ result,store,width,heap,store ▸ kept,store ▸ owned,allowed⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
