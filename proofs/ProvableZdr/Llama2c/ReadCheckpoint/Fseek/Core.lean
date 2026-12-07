import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Return
import ProvableZdr.Llama2c.Musl.Stdio.FtellCore

/-! `__fseeko_unlocked(f, 0, SEEK_END)` on the read-only checkpoint FILE, from entry to return:
the write window is cleared, `__stdio_seek` makes `lseek(3, 0, SEEK_END)`, and the nonnegative
file size clears `F_EOF` and the read window. The result is zero. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.Fseek
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

structure Activation where
  caller : Call
  snapshot : KernelData
  desc : Seek.Description snapshot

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
  noTimer : NoArmedTimer (linked a.caller)

set_option maxRecDepth 8192 in
theorem linkedField {c} (h : Fflush.Entry c) (off bits : Nat) (hi : off+bits/8≤Musl.Stdio.fileBytes) (lo : 0<bits/8)
    (away : off+bits/8≤32 ∨ 64≤off) :
    field (linked c) (fp c) off bits=field c.mem (fp c) off bits := by
  have mid : KeptBytes (Fflush.pushed c) (cleared c) _ :=
    (KeptBytes.store (Fflush.pushed c) (fp c+32) (0 : BitVec 128)).trans
      (KeptBytes.store _ (fp c+56) (0 : BitVec 64))
  have f := WriteRequest.fileAccessOfSpace h.file (mid.space.trans (Fflush.pushFrame c).space)
  unfold linked
  rw [show field (memStore (cleared c) (seekSlot c) seekPC) (fp c) off bits=field (cleared c) (fp c) off bits from
    (KeptBytes.store (cleared c) (seekSlot c) seekPC).load (f.readAt off _ hi lo).1 (fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      exact (f.apartFrame (Apart.of_space' (mid.space.trans (Fflush.pushFrame c).space)
        (h.apart 4)) off _ hi lo).symm)]
  exact clearedField h off bits hi lo away

theorem retGuard {c} (h : Fflush.Entry c) : memLoad (linked c) (seekSlot c) 64=seekPC := by
  have mid : KeptBytes (Fflush.pushed c) (cleared c) _ :=
    (KeptBytes.store (Fflush.pushed c) (fp c+32) (0 : BitVec 128)).trans
      (KeptBytes.store _ (fp c+56) (0 : BitVec 64))
  exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _
    (mid.writable ((Fflush.pushFrame c).writable (h.room.write 4 (by decide))))

def seekAct (inner : Call) {m} (eq : inner.mem=m) (d : Seek.Description m) : Seek.Activation :=
  Ftell.seekActivation inner eq d

theorem Ready.seek {a v inner} (h : Ready a) (child : Child a.caller v inner) :
    Seek.Ready (seekAct inner (child.memory.trans h.site) a.desc) := by
  let c := a.caller
  have frame := linkedFrame c
  have file := WriteRequest.fileAccessOfSpace h.entry.file frame.space
  change Seek.Ready ⟨inner,_⟩
  refine ⟨?_,?_,?_,.inr ?_,?_,?_,?_,?_,?_⟩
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
  · change NoArmedTimer inner.mem; rw [child.memory]; exact h.noTimer

def Post (a : Activation) (o : Out) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0=0 ∧ ∃ (v : Regs) (inner : Call) (eq : inner.mem=a.snapshot) (mid : Out),
    Child a.caller v inner ∧ Seek.Post (seekAct inner eq a.desc) mid rs ∧ o.store=final a.caller mid.store

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := Post a o rs ∧ o.values[22]=a.caller.args[22]

theorem seekNonneg {a v inner mid rs} (h : Ready a) (child : Child a.caller v inner)
    (post : Seek.Post (seekAct inner (child.memory.trans h.site) a.desc) mid rs) :
    (word mid.values 0).msb=false := by
  obtain ⟨_,_,_,_,tid,args,entry,cur,_,_,_,_,mode,_,value,_⟩ := post
  have bound := (Ftell.transport (child.memory.trans h.site) a.desc).sizeBound
  have small : Seek.position (Ftell.transport (child.memory.trans h.site) a.desc) args.arg3≤2^63-1 := by
    unfold Seek.position; split
    · exact (Ftell.transport (child.memory.trans h.site) a.desc).offsetBound
    · exact bound
  change word mid.values 0=BitVec.ofNat 64 (Seek.position (Ftell.transport (child.memory.trans h.site) a.desc) args.arg3) at value
  rw [value,BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat,decide_eq_false_iff_not]; omega

/-- The saved words and FILE access after the callback, from its memory frame. -/
theorem afterSeek {a v inner mid rs} (h : Ready a) (child : Child a.caller v inner)
    (post : Seek.Post (seekAct inner (child.memory.trans h.site) a.desc) mid rs) :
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

theorem Child.retStep {c v inner o} (h : Fflush.Entry c) (child : Child c v inner) (abi : inner.Returns o)
    (s : List (Frame KernelData)) :
    Thread.ret image (frames s) o=.next (block 6 Fn.__fseeko_unlocked.b6 o.values o.store s) := by
  have guard : inner.ret=seekPC := by unfold Call.ret; rw [child.memory,child.stack]; exact retGuard h
  have tag := abi.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) guard)
  unfold frames; rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookup]; rfl

theorem Child.resume {c v inner o} (child : Child c v inner) (r : Live c v) (abi : inner.Returns o) : Live c o.values := by
  have k := child.saved.trans abi.2.2
  refine ⟨?_,k.1.trans r.file,?_,?_,k.2.2.2.1.trans r.r13,k.2.2.2.2.1.trans r.r14,
    k.2.2.2.2.2.1.trans r.r15,k.2.2.2.2.2.2.trans r.ctrl⟩
  · rw [abi.2.1,child.stack]; unfold seekSlot StackWords.slot; dsimp; bv_omega
  · rw [k.2.1]; exact r.whence
  · exact k.2.2.1.trans r.offset

theorem noTimerAfter {a v inner mid rs} (h : Ready a) (child : Child a.caller v inner)
    (post : Seek.Post (seekAct inner (child.memory.trans h.site) a.desc) mid rs) :
    NoArmedTimer mid.store := by
  obtain ⟨_,_,_,_,tid,args,entry,cur,_,_,_,_,_,_,_,leave⟩ := post
  have before := entry.noArmedTimer (h.seek child).noTimer
  have res : NoArmedTimer (Seek.resulting (Seek.Description.afterPhase (Ftell.transport (child.memory.trans h.site) a.desc) entry cur) args.arg3) :=
    noArmedTimer_of_armedCount ((Seek.resultingCount _ _).trans (armedCount_eq_zero before))
  exact leave.noArmedTimer res

theorem budget : ∀ lim, CallsBudgetAt image "__fseeko_unlocked" spec lim 64 := by
  intro lim a v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t₀,w,start₀,front,live⟩ := enter h.entry h.rep h.whence []
  obtain ⟨inner,child,call⟩ := dispatch h.entry h.rep live []
  let seek := seekAct inner (child.memory.trans h.site) a.desc
  obtain ⟨u₀,entered₀,_⟩ := Seek.budget 0 seek _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.seek child⟩ (frames [])
  change Thread.enterFn image "__stdio_seek" inner.args inner.mem (frames [])=some u₀ at entered₀
  rw [entered₀] at call
  have prefix₀ := front.trans (StepsLe.blockAt lookup call (by decide : max 1 (Fn.__fseeko_unlocked.counts 5).length≤8))
  obtain ⟨t,u',start,lifted,prefix_,dfChild⟩ := Direction.nestedPrefix (f:="__fseeko_unlocked") (by decide) start₀ entered₀ prefix₀ s
  obtain ⟨u,entered,run⟩ := Seek.budget 0 seek _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.seek child⟩ (frames s)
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
      apply CallReturn.segment steps rfl s (noTimerAfter h child post)
        (fun loc => loc "__fseeko_unlocked" _ 6 _ lookup rfl)
      intro u ret
      have direction : o.values[22]=a.caller.args[22] :=
        (Direction.within (f:="__fseeko_unlocked") (b:=6) (by decide) (by rw [Thread.enter_of_func lookup]; rfl) steps).trans (df.trans dfChild)
      exact CallsEnd.of_returnThread ret ⟨⟨abi,val,w,inner,child.memory.trans h.site,mid,child,post,mem⟩,direction⟩ rfl
    · intro u rs stop impossible; exact impossible.elim
    · intro u rs fault impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono (by omega)

theorem contract : SatisfiesCalls image "__fseeko_unlocked" spec := fun N => ⟨64,budget N⟩

end ProvableZdr.Llama2c.ReadCheckpoint.Fseek
