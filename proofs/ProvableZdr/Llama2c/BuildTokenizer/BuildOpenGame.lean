import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenSite
import ProvableZdr.Llama2c.BuildTokenizer.BuildDiagnostic
import ProvableZdr.Llama2c.BuildTokenizer.BuildEdges

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Musl.Stdio BytePieces

abbrev openCtx (v w : Regs) (m : KernelData) : Call := ⟨w,openedMem v m⟩

theorem openGuard {v w m} (args : OpenArgs v w) (wr : Writable Img.image.code m (slot v) 8) :
    (openCtx v w m).ret=0x404402 := by
  let p := word v 5
  have kept := ((((initialFrame v m).trans (copyFrame p 5 7 _)).trans (copyFrame p 12 7 _)).trans
    (copyFrame p 19 7 _)).trans (copyFrame p 26 6 _)
  change memLoad (openedMem v m) (word w 4) 64=_
  rw [args.stack]
  exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ (kept.writable wr)

/-- Both fopen outcomes after initialization, at the linked call site. The
    continuation on success sees the same fopen activation and reply suffix.
    Failure runs fprintf and exit(1) starting in the returned store. -/
theorem openGame {K : Knows} {L : Lifting Img.image K} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (Q : List α → Thread KernelData → Prop)
    (e : OpenEnv) (v : Regs) (m : KernelData) (s : Frames) (limit budget diagBudget n : Nat)
    (run : CallsBudgetAt Img.image "fopen" (Llama2c.ReadCheckpoint.relax (Fopen.invariantSpec e.tid)) limit budget)
    (diag : CallsBudgetAt Img.image "fprintf" (Failure.openFile.messageSpec e.streams) limit diagBudget)
    (room : Room m (word v 5)) (wr : Writable Img.image.code m (slot v) 8)
    (site : ∀ w, OpenArgs v w → let c := openCtx v w m
      OpenLayout e c ∧ (Fopen.invariantSpec e.tid).size (e.context c)≤limit)
    (success : ∀ w, OpenArgs v w → ∀ o rs, (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs →
      word o.values 0≠0 → ∀ x, RegistersKeptBut [19] o.values x → CallsTaskEntry o.store e.tid →
      CallsSegment L e.tid obs Q n (base++callsObserved obs rs) (block 8 b8 x o.store s))
    (failure : ∀ w, OpenArgs v w → ∀ o rs, (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs →
      word o.values 0=0 → ∀ x, RegistersKeptBut [19] o.values x →
      MessageReady .openFile e.streams x o.store limit ∧ ∀ tail u, Reported .openFile e.streams x o.store tail →
        ExitOneAt e.streams e.tid u → Q (base++callsObserved obs (rs++tail)) u)
    (t : CallsTaskEntry m e.tid) :
    CallsSegment L e.tid obs Q (69+(budget+(2+max n (messageCostWith diagBudget)+1))) base (block 2 b2 v m s) := by
  obtain ⟨w,u,entered,path,args⟩ := beforeOpen v m s room wr
  let c := openCtx v w m
  obtain ⟨layout,sz⟩ := site w args
  have tag := openGuard args wr
  have readable : Readable c.mem c.rsp 8 := by
    have room := layout.heap.window.readAt (k:=0) (n:=8) (by decide) (by have := layout.top; omega)
    simpa using room
  have ret : c.Returnable := ⟨readable,tag ▸ (by decide)⟩
  obtain ⟨u',enter',game⟩ := run (e.context c) w c.mem sz (openSite layout args.mode ret) (frames 7 0x404402 s)
  obtain rfl : u'=u := Option.some.inj (enter'.symm.trans entered)
  obtain ⟨back,mem⟩ := (openFrame v m).eq
  have task : CallsTaskEntry c.mem e.tid := by change CallsTaskEntry (openedMem v m) e.tid; rw [mem]; exact t.of_tasks rfl rfl
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  apply CallsInvariant.steps (fun loc => loc "build_tokenizer" _ 2 _ lookup rfl) path
  apply Calls.resumeOrStop (game K L e.tid task.current task.alone α obs base) (store ▸ task)
  · intro o rs post cur
    have guard := post.1.1.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩:Value)) tag)
    have next : Thread.ret Img.image (frames 7 0x404402 s) o=.next (block 7 b7 o.values o.store s) := by
      unfold frames; rw [Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]; rfl
    refine ⟨_,next,?_⟩
    have loc (l : ExpiryLocalImage Img.image) := l "build_tokenizer" _ 7 (b7 Img.place_build_tokenizer) lookup rfl
    by_cases null : word o.values 0=0
    · obtain ⟨x,jump,kept⟩ := openFailed o.values o.store s null
      obtain ⟨ready,end_⟩ := failure w args o rs post null x kept
      have msg := messageGameWith (L:=L) obs (base++callsObserved obs rs) .openFile e.streams x o.store s limit diagBudget diag ready cur
      apply CallsInvariant.steps loc (StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup jump)
      apply (Calls.mapEnd msg ?_).mono (Nat.le_max_right ..)
      rintro acc u ⟨tail,reported,history,stopped⟩
      rw [history,List.append_assoc]
      simpa only [callsObserved,List.flatMap_append] using end_ tail u reported stopped
    · obtain ⟨x,jump,kept⟩ := opened o.values o.store s null
      exact CallsInvariant.steps loc (StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup jump)
        ((success w args o rs post null x kept cur).mono (Nat.le_max_left ..))
  · intro _ _ _ no; exact no.elim
  · intro _ _ _ no; exact no.elim

end ProvableZdr.Llama2c.BuildTokenizer.Build
