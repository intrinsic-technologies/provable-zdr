import ProvableZdr.Llama2c.BuildTokenizer.EncodeIndex
import ProvableZdr.Llama2c.BuildTokenizer.BuildMalloc
import ProvableZdr.Llama2c.Img.Evals104

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Img.Fn.encode

/-- Saved words in the encode frame just before its six pops and tail jump. -/
structure ReleaseRoom (c : Call) (v : Regs) (m : KernelData) : Prop where
  reads : ∀ off ∈ ([40,48,56,64,72,80] : List (BitVec 64)), Readable m (word v 4+off) 8
  stack : word v 4+88=c.rsp
  ret : memLoad m c.rsp 64=c.ret
  bx : memLoad m (word v 4+40) 64=word c.args 3
  bp : memLoad m (word v 4+48) 64=word c.args 5
  r12 : memLoad m (word v 4+56) 64=word c.args 12
  r13 : memLoad m (word v 4+64) 64=word c.args 13
  r14 : memLoad m (word v 4+72) 64=word c.args 14
  r15 : memLoad m (word v 4+80) 64=word c.args 15
  controls : savedControls v=savedControls c.args

structure ReleaseArgs (c : Call) (v w : Regs) (m : KernelData) : Prop where
  pointer : word w 7=word v 12
  stack : word w 4=c.rsp
  saved : CalleeSavedKept c.args w
  df : w[22]=v[22]
  ret : (⟨w,m⟩ : Call).ret=c.ret

theorem enterRelease (c : Call) (v : Regs) (m : KernelData) (s : Frames) (r : ReleaseRoom c v m) :
    ∃ w, (block 21 b21 v m s).blockStep Img.image=.ofOption (Thread.enterFn Img.image "free" w m s) ∧
      ReleaseArgs c v w m := by
  have read (i) (h : i∈([40,48,56,64,72,80] : List (BitVec 64))) :
      Readable m (Value.get 64 v[4]+i) 8 := r.reads i h
  rw [Thread.blockStep_enter encodeFn,b21_eval]
  simp only [read 40 (by decide), read 48 (by decide), read 56 (by decide), read 64 (by decide), read 72 (by decide), read 80 (by decide),↓reduceIte,Thread.transfer_jump_fn]
  refine ⟨_,rfl,rfl,r.stack,⟨r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,r.controls⟩,rfl,?_⟩
  change memLoad m (word v 4+88) 64=c.ret
  rw [r.stack]; exact r.ret

theorem ReleaseArgs.returns {c v w m o} (args : ReleaseArgs c v w m) (h : (⟨w,m⟩ : Call).Returns o) : c.Returns o :=
  ⟨args.ret ▸ h.1,args.stack ▸ h.2.1,args.saved.trans h.2.2⟩

def releaseSpec := Llama2c.ReadCheckpoint.relax (freeSpec replyRule)

/-- The public free contract receives the scratch pointer and original return
    stack. Its post filters out that pointer and preserves every surviving allocation. -/
theorem releaseGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (Q : List α → Thread KernelData → Prop)
    (c : Call) (v : Regs) (m : KernelData) (s : Frames) (r : ReleaseRoom c v m) (task : CallsTaskEntry m tid)
    (ready : ∀ w, ReleaseArgs c v w m → ∃ hc : HeapCall, hc.call=⟨w,m⟩ ∧ (freeSpec replyRule).pre hc w m ∧
      ∀ o rs u, ReturnThread Img.image s o u → (freeSpec replyRule).post hc o rs → c.Returns o →
        Q (acc++callsObserved obs rs) u) :
    CallsSegment L tid obs Q (9+callsBudget Img.image "free" releaseSpec 0) acc (block 21 b21 v m s) := by
  obtain ⟨w,site,args⟩ := enterRelease c v m s r
  obtain ⟨hc,child,pre,done_⟩ := ready w args
  obtain ⟨t,enter,game⟩ := Calls.budget (Llama2c.ReadCheckpoint.relax_satisfies (public_free_satisfies replyRule)) 0 hc w m (Nat.le_refl _) pre s
  rw [enter] at site
  have path := StepsN.of_blockStep (F:=ir Img.place_encode) encodeFn site
  apply (CallsInvariant.steps (fun loc => loc "encode" _ 21 _ encodeFn rfl) path ?_).mono
    (Nat.add_le_add_right (by decide : max 1 (((ir Img.place_encode).counts 21).length-0)≤9) _)
  apply Calls.mapEnd (game K L tid task.current task.alone α obs acc)
  rintro _ u ((⟨F,o,rs,fn_,end_,stack,out,post,rfl⟩ | ⟨_,_,no,_⟩) | ⟨_,_,no,_⟩)
  · have release := post
    obtain ⟨_,H,hp,_,_⟩ := release
    exact done_ o rs u ⟨F,fn_,end_,stack,out⟩ post (args.returns (child ▸ hp.returns))
  · exact no.elim
  · exact no.elim

end ProvableZdr.Llama2c.BuildTokenizer.Encode
