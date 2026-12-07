import ProvableZdr.Llama2c.Calls.FaultMap
import ProvableZdr.Llama2c.BuildTokenizer.BuildDiagnostic
import ProvableZdr.Llama2c.BuildTokenizer.FreadGame

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Musl.Stdio

set_option maxRecDepth 12000

abbrev readCtx (f : Field) (v w : Regs) (m : KernelData) : Call := ⟨w,pushed v (f.store v m) f.pc⟩

/-- The iteration geometry admits the actual fread and, on a zero count,
    the diagnostic in its post-store. The predicate quantifies over the
    concrete layouts, registers and stores, independently of games. -/
structure NullReadReady (f : Field) (session : Session) (v : Regs) (m : KernelData) (limit : Nat) : Prop where
  room : f.room v m
  stack : Writable Img.image.code m (slot v) 8
  read : ∀ w, ReadArgs f v w m → FreadNull.spec.pre (readCtx f v w m) w (readCtx f v w m).mem
  error : ∀ w, ReadArgs f v w m → ∀ o log, FreadNull.spec.post (readCtx f v w m) o log →
    ∀ x, RegistersKeptBut [19] o.values x → MessageReady .short session x o.store limit

inductive NullReadEnd (K : Knows) (tid : Tid) (f : Field) (session : Session) (v : Regs) (m : KernelData) :
    Log → Thread KernelData → Prop
  | fault (w u rs) (args : ReadArgs f v w m) (cert : Calls.ImageFaultEvidence K Img.image tid u)
      (site : FreadNull.spec.fault K (readCtx f v w m) tid u rs) : NullReadEnd K tid f session v m rs u
  | exit (w o x u reads writes) (args : ReadArgs f v w m)
      (short : FreadNull.spec.post (readCtx f v w m) o reads) (kept : RegistersKeptBut [19] o.values x)
      (reported : Reported .short session x o.store writes) (stopped : ExitOneAt session tid u) :
      NullReadEnd K tid f session v m (reads++writes) u

/-- A reachable NULL score or piece read either faults at the certified
    store or reports the short read and exits with status one, preserving
    every syscall reply in execution order. -/
theorem nullReadGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (f : Field) (session : Session)
    (v : Regs) (m : KernelData) (s : Frames) (limit : Nat) (ready : NullReadReady f session v m limit)
    (current : CallsTaskEntry m tid) :
    CallsSegment L tid obs (fun acc u => ∃ rs, NullReadEnd K tid f session v m rs u ∧ acc=base++callsObserved obs rs)
      (6+(147+((2+messageCost .short session limit)+1))) base (block f.label f.body v m s) := by
  obtain ⟨w,call,args⟩ := readCall f v m s ready.room ready.stack
  let c := readCtx f v w m
  obtain ⟨entry,entered,game⟩ := FreadNull.budget 0 c w c.mem (Nat.le_refl 0) (ready.read w args) (frames (f.label+1) f.pc s)
  rw [entered] at call
  have path := StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup call
  have taskMem : CallsTaskEntry (f.store v m) tid := by
    cases f with
    | header | score | length => exact current
    | piece =>
      obtain ⟨back,eq⟩ := memStore_kernel_eq m (word v 14) (word v 0)
      change CallsTaskEntry (memStore m (word v 14) (word v 0)) tid
      rw [eq]; exact current.of_tasks rfl rfl
  have task : CallsTaskEntry c.mem tid := taskPush taskMem f.pc
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have linkWr : Writable Img.image.code (f.store v m) (slot v) 8 := by
    cases f with
    | header | score | length => exact ready.stack
    | piece => exact (KeptBytes.store m (word v 14) (word v 0)).writable ready.stack
  have tag : c.ret=f.pc := by
    change memLoad c.mem (word w 4) 64=_
    rw [args.stack]
    exact memLoad_memStore_kernel Img.image.code (f.store v m) _ (by decide) (by decide) _ linkWr
  let Q := fun acc u => ∃ rs, NullReadEnd K tid f session v m rs u ∧ acc=base++callsObserved obs rs
  have segment : CallsSegment L tid obs Q (147+((2+messageCost .short session limit)+1)) base entry := by
    apply Calls.resumeOrStop (game K L tid task.current task.alone α obs base) (store ▸ task)
    · intro o rs post cur
      have ret := post.2.1
      have zero := post.2.2.2.1
      have guard := ret.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩:Value)) tag)
      have next : Thread.ret Img.image (frames (f.label+1) f.pc s) o=.next (block (f.label+1) f.afterBody o.values o.store s) := by
        unfold frames; rw [Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
        cases f <;> rfl
      obtain ⟨x,test_,kept⟩ := shortRead f o.values o.store s (by rw [zero]; decide)
      have path := StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup test_
      have loc (l : ExpiryLocalImage Img.image) := l "build_tokenizer" _ (f.label+1) (f.afterBody Img.place_build_tokenizer)
        lookup (show (ir Img.place_build_tokenizer).blocks (f.label+1)=some (f.afterBody Img.place_build_tokenizer) by cases f <;> rfl)
      have msg := messageGame (L:=L) obs (base++callsObserved obs rs) .short session x o.store s limit (ready.error w args o rs post x kept) cur
      have finish_ : CallsSegment L tid obs Q (messageCost .short session limit) (base++callsObserved obs rs) (block 22 b22 x o.store s) := by
        apply Calls.mapEnd msg
        rintro acc u ⟨tail,said,history,done_⟩
        exact ⟨rs++tail,.exit w o x u rs tail args post kept said done_,by simpa [callsObserved,List.flatMap_append] using history⟩
      refine ⟨_,next,(CallsInvariant.steps loc path finish_).mono ?_⟩
      have len : max 1 (((ir Img.place_build_tokenizer).counts (f.label+1)).length-0)=2 := by cases f <;> rfl
      change max 1 (((ir Img.place_build_tokenizer).counts (f.label+1)).length-0)+_≤_; rw [len]; exact Nat.le_refl _
    · intro _ _ _ no; exact no.elim
    · intro u rs fault failed; exact ⟨rs,.fault w u rs args fault failed,rfl⟩
  have loc (l : ExpiryLocalImage Img.image) := l "build_tokenizer" _ f.label (f.body Img.place_build_tokenizer)
    lookup (show (ir Img.place_build_tokenizer).blocks f.label=some (f.body Img.place_build_tokenizer) by cases f <;> rfl)
  have len : max 1 (((ir Img.place_build_tokenizer).counts f.label).length-0)≤6 := by cases f <;> decide
  exact (CallsInvariant.steps loc path segment).mono (by change max 1 (((ir Img.place_build_tokenizer).counts f.label).length-0)+_≤_; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Build
