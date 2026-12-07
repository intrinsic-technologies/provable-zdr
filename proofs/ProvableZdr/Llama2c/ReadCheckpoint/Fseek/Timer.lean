import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public
import ProvableZdr.Llama2c.Musl.Stdio.SeekTimerQuiet

namespace ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Timer
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

structure Ready (a : Activation) : Prop where
  entry : Fflush.Entry a.caller
  rep : FileRep a.caller.mem (fp a.caller) .checkpoint
  ret : a.caller.Returnable
  whence : (word a.caller.args 2).setWidth 32=2
  offset : word a.caller.args 6=0
  site : linked a.caller=a.snapshot
  quiet : CurrentQuiet (linked a.caller)
  handler : ∀ tid, (linked a.caller).current=some tid → ¬HandlerAt (linked a.caller) tid 0x410a6f
  kvm : NoKvm (linked a.caller)

theorem Ready.seek {a v inner} (h : Ready a) (child : Child a.caller v inner) :
    Seek.Timer.Ready (seekAct inner (child.memory.trans h.site) a.desc) := by
  let c := a.caller
  have frame := linkedFrame c
  have file := WriteRequest.fileAccessOfSpace h.entry.file frame.space
  change Seek.Timer.Ready ⟨inner,_⟩
  refine ⟨?_,?_,?_,.inr ?_,?_,?_,?_,?_⟩
  · change Readable inner.mem (word inner.args 7+120) 4; rw [child.file,child.memory]; exact file.readAt 120 4 (by decide) (by decide)
  · change field inner.mem (word inner.args 7) 120 32=3; rw [child.file,child.memory]
    exact (linkedField h.entry 120 32 (by decide) (by decide) (.inr (by decide))).trans h.rep.descriptor
  · exact child.offset.trans h.offset
  · exact child.mode.trans h.whence
  · change inner.Returnable
    refine ⟨?_,?_⟩
    · rw [child.stack,child.memory]; exact frame.readable (h.entry.room.read 4)
    · unfold Call.ret; rw [child.memory,child.stack,retGuard h.entry]; decide
  · change CurrentQuiet inner.mem; rw [child.memory]; exact h.quiet
  · change ∀ tid, inner.mem.current=some tid → ¬HandlerAt inner.mem tid 0x410a6f
    rw [child.memory]; exact h.handler
  · change NoKvm inner.mem; rw [child.memory]; exact h.kvm

def Post (a : Activation) (o : Out) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0=0 ∧ ∃ (v : Regs) (inner : Call) (eq : inner.mem=a.snapshot) (mid : Out),
    Child a.caller v inner ∧ Seek.Timer.Post (seekAct inner eq a.desc) mid rs ∧ TimersExpired (final a.caller mid.store) o.store

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := Post a o rs ∧ o.values[22]=a.caller.args[22]

theorem seekNonneg {a v inner mid rs} (h : Ready a) (child : Child a.caller v inner)
    (post : Seek.Timer.Post (seekAct inner (child.memory.trans h.site) a.desc) mid rs) :
    (word mid.values 0).msb=false := by
  obtain ⟨_,_,_,_,tid,args,_,_,entry,cur,_,_,_,_,mode,_,value,_⟩ := post
  have bound := (Ftell.transport (child.memory.trans h.site) a.desc).sizeBound
  have small : Seek.position (Ftell.transport (child.memory.trans h.site) a.desc) args.arg3≤2^63-1 := by
    unfold Seek.position; split
    · exact (Ftell.transport (child.memory.trans h.site) a.desc).offsetBound
    · exact bound
  change word mid.values 0=BitVec.ofNat 64 (Seek.position (Ftell.transport (child.memory.trans h.site) a.desc) args.arg3) at value
  rw [value,BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat,decide_eq_false_iff_not]; omega

/-- The saved words and FILE access after the callback, from its memory frame. -/
theorem afterSeek {a v inner mid rs} (h : Ready a) (child : Child a.caller v inner)
    (post : Seek.Timer.Post (seekAct inner (child.memory.trans h.site) a.desc) mid rs) :
    Back a.caller (final a.caller mid.store) ∧
      Writable image.code mid.store (fp a.caller) 4 ∧
      Writable image.code (memStore mid.store (fp a.caller) (memLoad mid.store (fp a.caller) 32 &&& 4294967279))
        (fp a.caller+8) 16 ∧
      Memory.space (final a.caller mid.store)=Memory.space a.caller.mem := by
  let c := a.caller
  have space := post.2.1
  have backing := post.2.2.1
  change mid.store.currentSpace?=inner.mem.currentSpace? at space
  change mid.store.backing=inner.mem.backing at backing
  rw [child.memory] at space backing
  have view : Memory.space mid.store=Memory.space (linked c) := congrArg (·.getD {}) space
  have fr := linkedFrame c
  have fileMid := WriteRequest.fileAccessOfSpace h.entry.file (view.trans fr.space)
  have wf : Writable image.code mid.store (fp c) 4 := by simpa [image_code] using fileMid.writeAt 0 4 (by decide) (by decide)
  have k₁ := KeptBytes.store mid.store (fp c) (memLoad mid.store (fp c) 32 &&& 4294967279)
  have file₁ := WriteRequest.fileAccessOfSpace fileMid k₁.space
  have w8 : Writable image.code (memStore mid.store (fp c) (memLoad mid.store (fp c) 32 &&& 4294967279)) (fp c+8) 16 :=
    file₁.writeAt 8 16 (by decide) (by decide)
  have k₂ := KeptBytes.store (memStore mid.store (fp c) (memLoad mid.store (fp c) 32 &&& 4294967279)) (fp c+8) (0 : BitVec 128)
  have kf : KeptBytes mid.store (final c mid.store) _ := k₁.trans k₂
  have sp₂ : Memory.space (final c mid.store)=Memory.space c.mem := kf.space.trans (view.trans fr.space)
  -- every stack word read back is apart from the two FILE stores
  have slotApart (i : Fflush.Slot) : ∀ w ∈ [(fp c,32/8)]++[(fp c+8,128/8)], Apart mid.store (StackWords.slot c i) 8 w.1 w.2 := by
    intro w hw
    have ap := Apart.of_space' (view.trans fr.space) (h.entry.apart i)
    simp only [List.mem_append,List.mem_singleton] at hw
    rcases hw with rfl|rfl
    · simpa using fileMid.apartFrame ap 0 4 (by decide) (by decide)
    · exact fileMid.apartFrame ap 8 16 (by decide) (by decide)
  have saved (i : Fflush.Slot) (hi : i.val≤3) : memLoad (final c mid.store) (StackWords.slot c i) 64=
      readSaved i (Fflush.spills c) (memLoad c.mem (StackWords.slot c i) 64) := by
    rw [kf.load (h.entry.room.read i).1 (slotApart i),Musl.memLoad_of_memory space backing]
    have mid₀ : KeptBytes (Fflush.pushed c) (linked c) _ :=
      ((KeptBytes.store (Fflush.pushed c) (fp c+32) (0 : BitVec 128)).trans
        (KeptBytes.store _ (fp c+56) (0 : BitVec 64))).trans (KeptBytes.store (cleared c) (seekSlot c) seekPC)
    rw [mid₀.load (h.entry.room.read i).1 (by
      intro w hw
      have pa : ∀ {x : BitVec 64} {n : Nat} {y : BitVec 64} {m : Nat}, Apart c.mem x n y m → Apart (Fflush.pushed c) x n y m :=
        fun hh => Apart.of_space' (Fflush.pushFrame c).space hh
      simp only [List.mem_append,List.mem_singleton] at hw
      rcases hw with (rfl|rfl)|rfl
      · exact pa (h.entry.file.apartFrame (h.entry.apart i) 32 16 (by decide) (by decide))
      · exact pa (h.entry.file.apartFrame (h.entry.apart i) 56 8 (by decide) (by decide))
      · exact pa (h.entry.room.apart i 4 (by intro eq; subst eq; exact absurd hi (by decide))))]
    apply save_load c h.entry.room i _ _ rfl
    intro x hx; simp only [Fflush.spills,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> dsimp <;> decide
  have rd (i : Fflush.Slot) : Readable (final c mid.store) (StackWords.slot c i) 8 :=
    ⟨(h.entry.room.read i).1,Accessible.of_space' sp₂ (h.entry.room.read i).2⟩
  have e3 : c.rsp-24=StackWords.slot c (3 : Fflush.Slot) := by unfold StackWords.slot; dsimp; bv_omega
  have e2 : c.rsp-24+8=StackWords.slot c (2 : Fflush.Slot) := by unfold StackWords.slot; dsimp; bv_omega
  have e1 : c.rsp-24+16=StackWords.slot c (1 : Fflush.Slot) := by unfold StackWords.slot; dsimp; bv_omega
  have e0 : c.rsp-24+24=StackWords.slot c (0 : Fflush.Slot) := by unfold StackWords.slot; dsimp; bv_omega
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,h.ret.2⟩,wf,w8,sp₂⟩
  · rw [e3]; exact rd 3
  · rw [e2]; exact rd 2
  · rw [e1]; exact rd 1
  · rw [e0]; exact rd 0
  · rw [e3,saved 3 (by decide)]; rfl
  · rw [e2,saved 2 (by decide)]; rfl
  · rw [e1,saved 1 (by decide)]; rfl
  · rw [e0,saved 0 (by decide)]; (simp [StackWords.slot,readSaved,Fflush.spills,Call.ret]) <;> rfl

theorem budget : ∀ lim, CallsBudgetAt image "__fseeko_unlocked" spec lim 64 := by
  intro lim a v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t₀,w,start₀,front,live⟩ := enter h.entry h.rep h.whence []
  obtain ⟨inner,child,call⟩ := dispatch h.entry h.rep live []
  let seek := seekAct inner (child.memory.trans h.site) a.desc
  obtain ⟨u₀,entered₀,_⟩ := Seek.Timer.budget 0 seek _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.seek child⟩ (frames [])
  change Thread.enterFn image "__stdio_seek" inner.args inner.mem (frames [])=some u₀ at entered₀
  rw [entered₀] at call
  have prefix₀ := front.trans (StepsLe.blockAt lookup call (by decide : max 1 (Fn.__fseeko_unlocked.counts 5).length≤8))
  obtain ⟨t,u',start,lifted,prefix_,dfChild⟩ := Direction.nestedPrefix (f:="__fseeko_unlocked") (by decide) start₀ entered₀ prefix₀ s
  obtain ⟨u,entered,run⟩ := Seek.Timer.budget 0 seek _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.seek child⟩ (frames s)
  change Thread.enterFn image "__stdio_seek" inner.args inner.mem (frames s)=some u at entered
  have same : u'=u := Option.some.inj (lifted.symm.trans entered)
  subst u'
  obtain ⟨j,cap,path⟩ := prefix_
  obtain ⟨back,store⟩ := (linkedFrame a.caller).eq
  have input := child.memory.trans store
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry inner.mem tid :=
    (show CallsTaskEntry a.caller.mem tid from ⟨cur,only⟩).of_tasks (by rw [input]) (by rw [input])
  have atEntry := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs acc) (23+(12+1)) acc u := by
    apply Calls.resumeOrStop (b:=12) (run K L tid nested.current nested.alone α obs acc) (atEntry ▸ nested)
    · rintro mid rs ⟨post,df⟩ _
      have pos := seekNonneg h child post
      obtain ⟨bk,wf,w8,_⟩ := afterSeek h child post
      obtain ⟨o,steps,abi,val,mem⟩ := finish (child.resume live post.1) pos wf w8 bk
      refine ⟨_,child.retStep h.entry post.1 s,?_⟩
      apply CallReturn.segmentReturning steps rfl s
        (fun loc => loc "__fseeko_unlocked" _ 6 _ lookup rfl)
      intro u actual elapsed ret
      have direction : o.values[22]=a.caller.args[22] :=
        (Direction.within (f:="__fseeko_unlocked") (b:=6) (by decide) (by rw [Thread.enter_of_func lookup]; rfl) steps).trans (df.trans dfChild)
      exact CallsEnd.of_returnThread ret ⟨⟨abi,val,w,inner,child.memory.trans h.site,mid,child,post,mem ▸ elapsed⟩,direction⟩ rfl
    · intro u rs stop impossible; exact impossible.elim
    · intro u rs fault impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono (by omega)

theorem contract : SatisfiesCalls image "__fseeko_unlocked" spec := fun N => ⟨64,budget N⟩

end ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Timer

namespace ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public.Timer
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

structure Ready (a : Fseek.Activation) : Prop where
  entry : Fflush.Entry a.caller
  rep : FileRep a.caller.mem (Fseek.fp a.caller) .checkpoint
  ret : a.caller.Returnable
  whence : (word a.caller.args 2).setWidth 32=2
  offset : word a.caller.args 6=0
  site : prepared a.caller=a.snapshot
  quiet : CurrentQuiet a.snapshot
  handler : ∀ tid, a.snapshot.current=some tid → ¬HandlerAt a.snapshot tid 0x410a6f
  kvm : NoKvm a.snapshot

theorem Ready.core {a inner} (h : Ready a) (tail : Tail a.caller inner) : Fseek.Timer.Ready (childActivation a inner) := by
  let c := a.caller
  have fr := Fflush.pushFrame c
  have view : Memory.space inner.mem=Memory.space c.mem := tail.memory ▸ fr.space
  have pc := tail.ret h.entry h.ret
  have addr (i : Fflush.Slot) : StackWords.slot inner i=StackWords.slot c i := by unfold StackWords.slot; rw [tail.stack]
  have file : FileAccess inner.mem (Fflush.fp inner) := by
    change FileAccess inner.mem (word inner.args 7); rw [tail.file]
    exact WriteRequest.fileAccessOfSpace h.entry.file view
  have rep : FileRep inner.mem (Fseek.fp inner) .checkpoint := by
    change FileRep inner.mem (word inner.args 7) .checkpoint
    rw [tail.memory,tail.file]
    apply h.rep.ofFieldsWithFlags fr.space
    · rw [Fflush.pushedField h.entry 0 32 (by decide) (by decide)]; exact h.rep.flags
    · intro off bits hi; exact Fflush.pushedField h.entry off bits hi.2.2 hi.2.1
  have site := tail.linked.trans h.site
  have fileEq : Fflush.fp inner=Fflush.fp c := tail.file
  refine ⟨⟨file,?_,?_,⟨?_,?_,?_⟩,?_⟩,rep,?_,?_,?_,site,?_,?_,?_⟩
  · rw [fileEq]; exact h.entry.nonnull
  · rw [tail.memory,fileEq]; exact (Fflush.pushedField h.entry 140 32 (by decide) (by decide)).trans h.entry.unlocked
  · intro i; rw [addr,tail.memory]; exact fr.readable (h.entry.room.read _)
  · intro i nz; rw [addr,tail.memory]; exact fr.writable (h.entry.room.write i nz)
  · intro i j ne; rw [addr,addr]; exact Apart.of_space' view (h.entry.room.apart i j ne)
  · intro i; rw [addr,fileEq]; exact Apart.of_space' view (h.entry.apart i)
  · exact ⟨by rw [tail.stack,tail.memory]; exact fr.readable h.ret.1,pc ▸ h.ret.2⟩
  · change (word inner.args 2).setWidth 32=2; rw [tail.whence]; exact h.whence
  · change word inner.args 6=0; rw [tail.offset]; exact h.offset
  · change CurrentQuiet (Fseek.linked inner); rw [site]; exact h.quiet
  · change ∀ tid, (Fseek.linked inner).current=some tid → ¬HandlerAt (Fseek.linked inner) tid 0x410a6f
    rw [site]; exact h.handler
  · change NoKvm (Fseek.linked inner); rw [site]; exact h.kvm

def Post (a : Fseek.Activation) (o : Fseek.Out) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0=0 ∧ ∃ inner, Tail a.caller inner ∧ Fseek.Timer.Post (childActivation a inner) o rs

def spec : CallsSpec true where
  Ctx := Fseek.Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := Post a o rs ∧ o.values[22]=a.caller.args[22]

theorem finish {a inner o rs} (h : Ready a) (tail : Tail a.caller inner)
    (body : Fseek.Timer.Post (childActivation a inner) o rs) : Post a o rs := by
  have abi := body.1
  have pc := tail.ret h.entry h.ret
  exact ⟨⟨abi.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) pc),abi.2.1.trans (congrArg (·+8) tail.stack),
    tail.saved.trans abi.2.2⟩,body.2.1,inner,tail,body⟩

theorem budget : ∀ lim, CallsBudgetAt image "fseek" spec lim 80 := by
  intro lim a v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t₀,inner,start₀,child,go⟩ := enter h.entry h.ret []
  obtain ⟨u₀,ent₀⟩ : ∃ u₀, Thread.enterFn image "__fseeko_unlocked" inner.args inner.mem []=some u₀ := by
    rw [Thread.enterFn_of_func Fseek.lookup]; exact ⟨_,rfl⟩
  obtain ⟨t,u',start,childEnt,route,dfChild⟩ :=
    Direction.tailPrefix (f:="fseek") (by decide) start₀ ent₀ (go u₀ ent₀) s
  obtain ⟨u,entered,body⟩ := Fseek.Timer.budget 0 (childActivation a inner) _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.core child⟩ s
  have same : u'=u := Option.some.inj (childEnt.symm.trans entered)
  subst u'
  obtain ⟨j,cap,path⟩ := route
  obtain ⟨back,store⟩ := (Fflush.pushFrame a.caller).eq
  have input := child.memory.trans store
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry inner.mem tid :=
    (show CallsTaskEntry a.caller.mem tid from ⟨cur,only⟩).of_tasks (by rw [input]) (by rw [input])
  have segment := Calls.mapEnd (body K L tid nested.current nested.alone α obs acc)
    (Q:=fun observed u => CallsEnd image spec a s tid obs acc observed u K) (by
      intro observed end_ endpoint
      rcases endpoint with ((⟨F,o,rs,found,last,stack,what,post,log⟩|⟨_,_,impossible,_⟩)|⟨_,_,impossible,_⟩)
      · exact CallsEnd.of_returnThread ⟨F,found,last,stack,what⟩ ⟨finish h child post.1,post.2.trans dfChild⟩ log
      · exact impossible.elim
      · exact impossible.elim)
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path segment).mono (by omega)

/-- **Public `fseek` satisfies its contract** for SEEK_END at offset zero on the checkpoint FILE. -/
theorem contract : SatisfiesCalls image "fseek" spec := fun N => ⟨80,budget N⟩

/-- A successful SEEK_END changes only a regular description's offset.
    The caller's reachable timers stay quiet across both returns. -/
theorem Post.reachable {a o rs} (post : Post a o rs) {s : KernelState} {tid}
    (mem : s.external = a.caller.mem) (current : s.external.current = some tid)
    (quiet : ReachableTimersQuiet s tid) : ReachableTimersQuiet {s with external := o.store} tid := by
  obtain ⟨_,_,inner,tail,_,_,v,writer,eq,mid,child,seek,elapsed⟩ := post
  obtain ⟨_,push⟩ := (Fflush.pushFrame a.caller).eq
  obtain ⟨_,spills⟩ := (linkedFrame inner).eq
  have innerMem := tail.memory.trans push
  have writerMem := child.memory.trans spills
  have active : writer.mem.current = some tid := by rw [writerMem,innerMem]; exact mem ▸ current
  have start : ReachableTimersQuiet {s with external := writer.mem} tid := by
    unfold ReachableTimersQuiet LinuxUserPrelude.descriptorFile? at quiet ⊢
    rw [writerMem,innerMem,←mem]; exact quiet
  have kept := Seek.Timer.Post.reachable seek (s := {s with external := writer.mem}) rfl active start
  apply expiredReachableTimers (s := {s with external := final inner mid.store}) elapsed
  obtain ⟨_,back⟩ := ((KeptBytes.store mid.store (fp inner)
    (memLoad mid.store (fp inner) 32 &&& 4294967279)).trans (KeptBytes.store _ (fp inner+8) (0 : BitVec 128))).eq
  unfold final
  rw [back]
  exact kept

end ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public.Timer
