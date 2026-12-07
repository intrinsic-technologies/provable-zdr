import ProvableZdr.Llama2c.BuildTokenizer.FreeEdges

namespace ProvableZdr.Llama2c.BuildTokenizer.Free
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.free_tokenizer Mallocng

/-- At free_tokenizer's tail jump, RBX and RBP are popped. The other four
    saved registers and the two control values have survived the earlier frees. -/
structure TailRoom (c : Call) (v : Regs) (m : KernelData) (sorted : BitVec 64) : Prop where
  slot : Readable m (word v 5+16) 8
  value : memLoad m (word v 5+16) 64=sorted
  readBX : Readable m (word v 4+8) 8
  readBP : Readable m (word v 4+16) 8
  bx : memLoad m (word v 4+8) 64=word c.args 3
  bp : memLoad m (word v 4+16) 64=word c.args 5
  stack : word v 4+24=c.rsp
  ret : memLoad m c.rsp 64=c.ret
  r12 : word v 12=word c.args 12
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  controls : savedControls v=savedControls c.args

structure TailArgs (c : Call) (sorted : BitVec 64) (w : Regs) (m : KernelData) : Prop where
  ptr : word w 7=sorted
  sp : word w 4=c.rsp
  saved : CalleeSavedKept c.args w
  ret : (⟨w,m⟩ : Call).ret=c.ret
  /-- The direction flag is clear at the tail call, as after every earlier free. -/
  df : w[22].get 1=0

/-- The tail jump reuses the outer return word and callee-saved bank. -/
theorem TailArgs.returns {c sorted w m hc o J} (args : TailArgs c sorted w m)
    (call : hc.call=⟨w,m⟩) (post : HeapPost hc o J freeScratch none) : c.Returns o := by
  have abi := call ▸ post.returns
  exact ⟨args.ret ▸ abi.1,args.sp ▸ abi.2.1,args.saved.trans abi.2.2⟩

theorem tailSite {c v m sorted} (s : Frames) (r : TailRoom c v m sorted) (df : v[22].get 1=0) :
    ∃ w, (block 6 b6 v m s).blockStep Img.image=.ofOption (Thread.enterFn Img.image "free" w m s) ∧ TailArgs c sorted w m := by
  obtain ⟨rd,val,rx,rp,bx,bp,sp,ret,r12,r13,r14,r15,ctrl⟩ := r
  unfold word at rd val rx rp bx bp sp
  rw [Thread.blockStep_enter lookup,b6_eval]
  simp only [rd,rx,rp,↓reduceIte,Thread.transfer_jump_fn]
  refine ⟨_,rfl,val,sp,⟨bx,bp,r12,r13,r14,r15,ctrl⟩,?_,df⟩
  change memLoad m (Value.get 64 v[4]+24) 64=c.ret
  rw [sp]; exact ret

abbrev heapSpec := Llama2c.ReadCheckpoint.relax (freeSpec replyRule)
noncomputable def heapCost := callsBudget Img.image "free" heapSpec 0

theorem tailGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type} (obs : KernelState → Decision → List α)
    (acc : List α) (Q : List α → Thread KernelData → Prop) {c v m sorted} (s : Frames) (room : TailRoom c v m sorted)
    (df : v[22].get 1=0)
    (task : CallsTaskEntry m tid) (ready : ∀ w, TailArgs c sorted w m → ∃ hc : HeapCall, hc.call=⟨w,m⟩ ∧ (freeSpec replyRule).pre hc w m ∧
      ∀ o tail u, ReturnThread Img.image s o u → (freeSpec replyRule).post hc o tail → c.Returns o → Q (acc++callsObserved obs tail) u) :
    CallsSegment L tid obs Q (5+heapCost) acc (block 6 b6 v m s) := by
  obtain ⟨w,site,args⟩ := tailSite s room df
  obtain ⟨hc,call,pre,next⟩ := ready w args
  obtain ⟨t,enter,game⟩ := Calls.budget (Llama2c.ReadCheckpoint.relax_satisfies (public_free_satisfies replyRule)) 0 hc w m (Nat.le_refl _) pre s
  rw [enter] at site
  apply (CallsInvariant.steps (fun map => map "free_tokenizer" _ 6 _ lookup rfl) (StepsN.of_blockStep (F:=ir Img.place_free_tokenizer) lookup site) ?_).mono
    (Nat.add_le_add_right (by decide : max 1 (((ir Img.place_free_tokenizer).counts 6).length-0)≤5) _)
  apply Calls.mapEnd (game K L tid task.current task.alone α obs acc)
  rintro _ u ((⟨F,o,rs,fn_,end_,stack,out,post,rfl⟩|⟨_,_,no,_⟩)|⟨_,_,no,_⟩)
  · have returned := post
    obtain ⟨_,H,hp,_,_⟩ := returned
    exact next o rs u ⟨F,fn_,end_,stack,out⟩ post
      (args.returns call hp)
  · exact no.elim
  · exact no.elim

end ProvableZdr.Llama2c.BuildTokenizer.Free
