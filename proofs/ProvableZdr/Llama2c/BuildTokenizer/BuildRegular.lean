import ProvableZdr.Llama2c.BuildTokenizer.BuildNullRead
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecord
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegular

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Musl.Stdio

/-- Admission for one positive-size read into an available destination. A short
    item starts the diagnostic in the actual post-store. -/
structure ReadReady (f : Field) (session : Session) (v : Regs) (m : KernelData) (limit : Nat) : Prop where
  room : f.room v m
  stack : Writable Img.image.code m (slot v) 8
  size : (f.size v).toNat≤limit
  read : ∀ w, ReadArgs f v w m → Fread.RegularReady (readCtx f v w m)
  error : ∀ w, ReadArgs f v w m → ∀ o log, Fread.regularSpec.post (readCtx f v w m) o log →
    word o.values 0=0 → ∀ x, RegistersKeptBut [19] o.values x → MessageReady .short session x o.store limit

private theorem storedTask {tid v m} (f : Field) (t : CallsTaskEntry m tid) : CallsTaskEntry (f.store v m) tid := by
  cases f with
  | header | score | length => exact t
  | piece =>
    obtain ⟨_,e⟩ := memStore_kernel_eq m (word v 14) (word v 0)
    change CallsTaskEntry (memStore m _ _) tid
    rw [e]; exact t.of_tasks rfl rfl

private theorem readGuard {f v w m} (args : ReadArgs f v w m) (wr : Writable Img.image.code m (slot v) 8) :
    (readCtx f v w m).ret=f.pc := by
  change memLoad _ (word w 4) 64=_
  rw [args.stack]
  apply memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide)
  cases f with
  | header | score | length => exact wr
  | piece => exact (KeptBytes.store m (word v 14) (word v 0)).writable wr

/-- The success continuation receives the completed fread, its exact history
    and the comparison's register frame. A short read runs fwrite and exit(1). -/
theorem regularReadGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (Q : List α → Thread KernelData → Prop)
    (f : Field) (session : Session) (v : Regs) (m : KernelData) (s : Frames) (limit n : Nat)
    (ready : ReadReady f session v m limit) (current : CallsTaskEntry m tid)
    (full : ∀ w, ReadArgs f v w m → ∀ o rs, Fread.regularSpec.post (readCtx f v w m) o rs →
      word o.values 0=1 → ∀ x, RegistersKeptBut [19] o.values x → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q n (base++callsObserved obs rs) (block (f.label+2) f.successBody x o.store s))
    (stop : ∀ w, ReadArgs f v w m → ∀ o rs, Fread.regularSpec.post (readCtx f v w m) o rs →
      word o.values 0=0 → ∀ x, RegistersKeptBut [19] o.values x → ∀ u tail,
      Reported .short session x o.store tail → ExitOneAt session tid u → Q (base++callsObserved obs (rs++tail)) u) :
    CallsSegment L tid obs Q (6+((144*limit+100)+(2+max n (messageCost .short session limit)+1))) base
      (block f.label f.body v m s) := by
  obtain ⟨w,call,args⟩ := readCall f v m s ready.room ready.stack
  let c := readCtx f v w m
  have sz : Fread.regularSpec.size c≤limit := by change (word w 6).toNat≤_; rw [args.size]; exact ready.size
  obtain ⟨u,entered,game⟩ := Fread.regular_budget limit c w c.mem sz ⟨⟨rfl,rfl⟩,ready.read w args⟩ (frames (f.label+1) f.pc s)
  rw [entered] at call
  have path := StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup call
  have task : CallsTaskEntry c.mem tid := taskPush (storedTask (v:=v) f current) f.pc
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  let cost := max n (messageCost .short session limit)
  have seg : CallsSegment L tid obs Q ((144*limit+100)+(2+cost+1)) base u := by
    apply Calls.resumeOrStop (game K L tid task.current task.alone α obs base) (store ▸ task)
    · intro o rs post cur
      have guard := post.1.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩:Value)) (readGuard args ready.stack))
      have next : Thread.ret Img.image (frames (f.label+1) f.pc s) o=.next (block (f.label+1) f.afterBody o.values o.store s) := by
        unfold frames; rw [Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
        cases f <;> rfl
      refine ⟨_,next,?_⟩
      have loc (l : ExpiryLocalImage Img.image) := l "build_tokenizer" _ (f.label+1) (f.afterBody Img.place_build_tokenizer)
        lookup (show (ir Img.place_build_tokenizer).blocks (f.label+1)=some (f.afterBody Img.place_build_tokenizer) by cases f <;> rfl)
      have len : max 1 (((ir Img.place_build_tokenizer).counts (f.label+1)).length-0)=2 := by cases f <;> rfl
      rcases post.2.1.items with one | zero
      · obtain ⟨x,passed,kept⟩ := fullRead f o.values o.store s one
        have done_ := full w args o rs post one x kept cur
        have steps := StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup passed
        exact (CallsInvariant.steps loc steps (done_.mono (Nat.le_max_left ..))).mono (by
          change max 1 (((ir Img.place_build_tokenizer).counts (f.label+1)).length-0)+_≤_; rw [len]; exact Nat.le_refl _)
      · obtain ⟨x,failed,kept⟩ := shortRead f o.values o.store s (by rw [zero]; decide)
        have steps := StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup failed
        have error := messageGame (L:=L) obs (base++callsObserved obs rs) .short session x o.store s limit
          (ready.error w args o rs post zero x kept) cur
        have finish_ : CallsSegment L tid obs Q cost (base++callsObserved obs rs) (block 22 b22 x o.store s) := by
          apply (Calls.mapEnd error ?_).mono (Nat.le_max_right ..)
          rintro acc t ⟨tail,reported,log,stopped⟩
          rw [log,List.append_assoc]
          simpa only [callsObserved,List.flatMap_append,List.append_assoc] using stop w args o rs post zero x kept t tail reported stopped
        exact (CallsInvariant.steps loc steps finish_).mono (by
          change max 1 (((ir Img.place_build_tokenizer).counts (f.label+1)).length-0)+_≤_; rw [len]; exact Nat.le_refl _)
    · intro _ _ _ no; exact no.elim
    · intro _ _ _ no; exact no.elim
  have loc (l : ExpiryLocalImage Img.image) := l "build_tokenizer" _ f.label (f.body Img.place_build_tokenizer)
    lookup (show (ir Img.place_build_tokenizer).blocks f.label=some (f.body Img.place_build_tokenizer) by cases f <;> rfl)
  have len : max 1 (((ir Img.place_build_tokenizer).counts f.label).length-0)≤6 := by cases f <;> decide
  exact (CallsInvariant.steps loc path seg).mono (by change max 1 (((ir Img.place_build_tokenizer).counts f.label).length-0)+_≤_; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Build
