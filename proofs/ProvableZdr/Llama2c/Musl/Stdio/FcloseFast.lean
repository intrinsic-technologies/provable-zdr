import ProvableZdr.Llama2c.Musl.Stdio.FcloseHooks
import ProvableZdr.Llama2c.Musl.Stdio.FcloseNull
import ProvableZdr.Llama2c.Musl.Stdio.Unlist
import ProvableZdr.Llama2c.Musl.Stdio.OpenList

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem HookArgs.returnable {i c m v inner} (h : HookArgs i c m v inner) (read : Readable m (childSlot c) 8)
    (write : Writable code m (childSlot c) 8) : inner.Returnable := by
  refine ⟨?_,?_⟩
  · rw [h.sp,h.store]; exact (KeptBytes.store m _ i.pc).readable read
  · rw [h.guard write]; cases i <;> decide

/-- Return through the checked guard to this fclose continuation, carrying
the callee's postcondition along with the FILE and accumulated status. -/
theorem runHook (i : Hook) {c v m} {S : FnSpec KernelData} (ctx : Call → S.Ctx) {N : Nat}
    (body : SatisfiesWithin image i.target S (fun _ => N)) (r : Live c v) (wr : Writable code m (childSlot c) 8)
    (read : i=.getln → Readable m (fp c+168) 8)
    (pre : ∀ inner, HookArgs i c m v inner → S.pre (ctx inner) inner.args inner.mem)
    (abi : ∀ inner o, S.post (ctx inner) o → inner.Returns o) (s : List (Frame KernelData)) :
    ∃ inner o, HookArgs i c m v inner ∧ S.post (ctx inner) o ∧
      StepsLe image (i.cost+(N+1)) (block i.source i.body v m s)
        (block (i.source+1) i.resumeBody o.values o.store s) ∧ Live c o.values ∧ word o.values 5=word v 5 := by
  obtain ⟨inner,call,args⟩ := dispatch i r wr read s
  obtain ⟨o,post,resume⟩ := StepsLe.call body lookup call (pre inner args)
  have ret := abi inner o post
  have path := resume _ (by rw [ret.1,args.guard wr]; cases i <;> rfl) (i.enter o.values o.store s)
  have len : max 1 ((Fn.fclose.counts i.source).length-0)=i.cost := by cases i <;> decide
  exact ⟨inner,o,args,post,path.mono (by change max 1 ((Fn.fclose.counts i.source).length-0)+(N+1)≤_; rw [len]; exact Nat.le_refl _),args.back r ret⟩

/-- Run the weak unlist hook, the no-wait unlock, or free(NULL). Each
returns with just the direct call's return address written. -/
inductive Fast : Hook → Prop where | unlist : Fast .unlist | unlock : Fast .unlock | getln : Fast .getln

structure FastRoom (i : Hook) (c : Call) (m : KernelData) : Prop where
  read : Readable m (childSlot c) 8
  write : Writable code m (childSlot c) 8
  lock : i=.unlock → Readable m 0x4177b8 4 ∧ memLoad m 0x4177b8 32=0 ∧ Apart m 0x4177b8 4 (childSlot c) 8
  getln : i=.getln → Readable m (fp c+168) 8 ∧ field m (fp c) 168 64=0

theorem fast {i c v m} (site : Fast i) (r : Live c v) (h : FastRoom i c m) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 8 (block i.source i.body v m s) (block (i.source+1) i.resumeBody w (called c m i.pc) s) ∧
      Live c w ∧ word w 5=word v 5 := by
  cases site with
  | unlist =>
    obtain ⟨inner,o,args,post,path,end_⟩ := runHook .unlist (S:=unlistSpec) id unlist_locked_file_within r h.write
      (fun e => nomatch e) (fun _ a => ⟨⟨rfl,rfl⟩,a.returnable h.read h.write⟩) (fun _ _ z => z.1) s
    have mem : o.store=called c m Hook.unlist.pc := post.2.trans args.store
    rw [mem] at path; exact ⟨_,path.mono (by decide),end_⟩
  | unlock =>
    obtain ⟨rd,val,apart⟩ := h.lock rfl
    obtain ⟨inner,o,args,post,path,end_⟩ := runHook .unlock (S:=ListLock.listUnlockSpec) id ListLock.list_unlock_within r h.write
      (fun e => nomatch e) (fun inner a => by
        refine ⟨⟨rfl,rfl⟩,a.returnable h.read h.write,?_,?_⟩
        · rw [a.store]; exact (KeptBytes.store m _ Hook.unlock.pc).readable rd
        · rw [a.store]; exact (memLoad_memStore_apart_kernel m _ (by decide) apart).trans val) (fun _ _ z => z.1) s
    have mem : o.store=called c m Hook.unlock.pc := post.2.trans args.store
    rw [mem] at path; exact ⟨_,path.mono (by decide),end_⟩
  | getln =>
    obtain ⟨rd,val⟩ := h.getln rfl
    obtain ⟨inner,o,args,post,path,end_⟩ := runHook .getln (S:=nullSpec) id nullWithin r h.write
      (fun _ => rd) (fun _ a => ⟨⟨rfl,rfl⟩,a.returnable h.read h.write,(a.arg _ rfl).trans val⟩) (fun _ _ z => z.1) s
    have mem : o.store=called c m Hook.getln.pc := post.2.trans args.store
    rw [mem] at path; exact ⟨_,path.mono (by decide),end_⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
