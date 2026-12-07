import ProvableZdr.Llama2c.BuildTokenizer.EncodeAllocSite
import ProvableZdr.Llama2c.BuildTokenizer.EncodeSort
import ProvableZdr.Llama2c.BuildTokenizer.BuildMalloc
import ProvableZdr.Llama2c.Img.Evals101
import ProvableZdr.Llama2c.Img.Evals108

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Img.Fn.encode
set_option maxRecDepth 12000

/-- The linked call requests 57 bytes for two pieces and their terminator or
    512,000 bytes for the index. The index call first saves the count at RSP+4. -/
theorem enterMalloc (a : Allocation) (c : Call) (s : Frames) (r : AllocRoom a c) :
    ∃ w, (block a.label a.body c.args c.mem s).blockStep Img.image=.ofOption
      (Thread.enterFn Img.image "malloc" w (a.child c w).mem
        (.call "encode" (a.label+1) (some ⟨64,a.guard⟩)::s)) ∧ AllocArgs a c w := by
  obtain ⟨push,fields⟩ := r
  change Writable Img.image.code c.mem (Value.get 64 c.args[4]-8) 8 at push
  cases a with
  | scratch =>
    obtain ⟨rd,mx⟩ := fields
    unfold word at rd mx
    have addr : Img.place_encode.pc code 20=0x4046b2 := by decide +kernel
    simp only [Allocation.label,Allocation.body,Thread.blockStep_enter encodeFn,b2_eval]
    simp only [rd,mx,push,↓reduceIte,Thread.transfer_call_fn,addr]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,by program_kept_but⟩⟩
  | index =>
    obtain ⟨rd,n,spill⟩ := fields
    unfold word at rd n
    change Writable Img.image.code c.mem (Value.get 64 c.args[4]+4) 4 at spill
    have addr : Img.place_encode.pc code 214=0x4049cd := by decide +kernel
    simp only [Allocation.label,Allocation.body,Thread.blockStep_enter encodeFn,b45_eval]
    simp only [rd,n,spill,writable_memStore_iff,push,↓reduceIte,Thread.transfer_call_fn,addr]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,by program_kept_but⟩⟩

/-- The index result is installed even when malloc returns zero. The
    spilled count selects the 32,000-iteration path in both cases. -/
theorem indexResult (c : Call) (s : Frames) (rd : Readable c.mem (c.rsp+4) 4)
    (count : memLoad c.mem (c.rsp+4) 32=32000) (slot : Writable Img.image.code c.mem (word c.args 13+16) 8) :
    ∃ w, (block 46 b46 c.args c.mem s).blockStep Img.image=.next
      (block 47 b47 w (memStore c.mem (word c.args 13+16) (word c.args 0)) s) ∧
      w[7]=⟨64,word c.args 0⟩ ∧ word w 2=32000 ∧ RegistersKeptBut [2,7,19,20,21] c.args w := by
  change Readable c.mem (Value.get 64 c.args[4]+4) 4 at rd
  change memLoad c.mem (Value.get 64 c.args[4]+4) 32=32000 at count
  unfold word at slot
  rw [Thread.blockStep_enter encodeFn,b46_eval]
  simp only [rd,count,slot,↓reduceIte]
  change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
  rw [Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

/-- The chat BOS branch moves the scratch result, including zero, into R12. -/
theorem scratchResult (c : Call) (s : Frames) (bos : (word c.args 15).setWidth 8=1) :
    ∃ w, (block 3 b3 c.args c.mem s).blockStep Img.image=.next (block 22 b22 w c.mem s) ∧
      w[12]=⟨64,word c.args 0⟩ ∧ RegistersKeptBut [12,19] c.args w := by
  unfold word at bos
  rw [Thread.blockStep_enter encodeFn,b3_eval]
  simp only [bos,BitVec.and_self,Refine.testFlags_ZF,BitVec.reduceBEq,Bool.not_false,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func encodeFn,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,rfl,by program_kept_but⟩

/-- The allocator proof supplies malloc's implementation at its public heap spec. Both
    encode calls deliver its full post and reply history to the actual return PC. -/
theorem mallocGame (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type} (obs : KernelState → Decision → List α)
    (base : List α) (Q : List α → Thread KernelData → Prop) (a : Allocation) (c : Call) (s : Frames) (n : Nat)
    (room : AllocRoom a c) (task : CallsTaskEntry c.mem tid)
    (admits : ∀ w, AllocArgs a c w → ∃ hc : HeapCall, hc.call=a.child c w ∧ Build.allocSpec.pre hc w (a.child c w).mem ∧
      ∀ o rs, Build.allocSpec.post hc o rs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q n (base++callsObserved obs rs) (block (a.label+1) a.after o.values o.store s)) :
    CallsSegment L tid obs Q (10+(callsBudget Img.image "malloc" Build.allocSpec 0+(n+1))) base
      (block a.label a.body c.args c.mem s) := by
  obtain ⟨w,site,args⟩ := enterMalloc a c s room
  obtain ⟨hc,call,pre,continue_⟩ := admits w args
  let st : Frames := .call "encode" (a.label+1) (some ⟨64,a.guard⟩)::s
  obtain ⟨u,entered,game⟩ := Calls.budget (Llama2c.ReadCheckpoint.relax_satisfies (public_malloc_of_impl mallocA))
    0 hc w _ (Nat.le_refl _) pre st
  change _=Thread.Outcome.ofOption (Thread.enterFn Img.image "malloc" w (a.child c w).mem st) at site
  rw [entered] at site
  have path := StepsN.of_blockStep (F:=ir Img.place_encode) encodeFn site
  have fr := (a.frame c).trans (KeptBytes.store (a.prepared c) (c.rsp-8) a.guard)
  obtain ⟨_,eq⟩ := fr.eq
  have cur : CallsTaskEntry (a.child c w).mem tid := by
    change CallsTaskEntry (memStore (a.prepared c) (c.rsp-8) a.guard) tid
    rw [eq]; exact task.of_tasks rfl rfl
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tag : hc.call.ret=a.guard := by rw [call]; exact a.returnWord room args
  have seg : CallsSegment L tid obs Q (callsBudget Img.image "malloc" Build.allocSpec 0+(n+1)) base u := by
    apply Calls.resumeOrStop (game K L tid cur.current cur.alone α obs base) (store ▸ cur)
    · intro o rs post current
      have hp := post
      obtain ⟨_,_,heap,_,_⟩ := hp
      have guard := heap.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩:Value)) tag)
      have ret : Thread.ret Img.image st o=.next (block (a.label+1) a.after o.values o.store s) := by
        unfold st; rw [Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func encodeFn]
        cases a <;> rfl
      exact ⟨_,ret,continue_ o rs post current⟩
    · intro _ _ _ no; exact no.elim
    · intro _ _ _ no; exact no.elim
  have loc (l : ExpiryLocalImage Img.image) := l "encode" _ a.label (a.body Img.place_encode)
    encodeFn (show (ir Img.place_encode).blocks a.label=some (a.body Img.place_encode) by cases a <;> rfl)
  have len : max 1 (((ir Img.place_encode).counts a.label).length-0)≤10 := by cases a <;> decide
  exact (CallsInvariant.steps loc path seg).mono (by change max 1 (((ir Img.place_encode).counts a.label).length-0)+_≤_; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Encode
