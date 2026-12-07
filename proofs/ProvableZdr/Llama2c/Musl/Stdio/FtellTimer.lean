import ProvableZdr.Llama2c.Musl.Stdio.FtellPublic
import ProvableZdr.Llama2c.Musl.Stdio.SeekTimerCall

namespace ProvableZdr.Llama2c.Musl.Stdio.Ftell.Timer
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem exitFrame {c v} {a : Seek.Activation} {mid rs} (h : Entry c) (child : Child c v a.caller) (seek : Seek.Timer.Post a mid rs) :
    ExitFrame c mid.store ∧ Memory.space mid.store=Memory.space c.mem ∧
      (∀ off bits, 0<bits/8 → off+bits/8≤fileBytes → field mid.store (fp c) off bits=field c.mem (fp c) off bits) := by
  have space := seek.2.1
  have backing := seek.2.2.1
  rw [child.memory] at space backing
  have view := congrArg (·.getD {}) space
  have fr := linkedFrame c
  have stack (i : Slot) (hi : i.val≤1) : memLoad mid.store (slot c i) 64=
      readSaved i (spills c) (memLoad c.mem (slot c i) 64) := by
    rw [Musl.memLoad_of_memory space backing]
    apply ((KeptBytes.store (pushed c) (seekSlot c) seekPC).load (h.room.read i).1 (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' (pushFrame c).space (h.room.apart i 2 (by intro eq; subst i; contradiction)))).trans
    apply save_load c h.room i _ _ rfl
    intro x hx; obtain rfl := List.mem_singleton.mp hx; dsimp; decide
  refine ⟨⟨?_,?_,?_,h.ret.2⟩,view.trans fr.space,?_⟩
  · intro i _; exact ⟨(h.room.read i).1,Accessible.of_space' (view.trans fr.space) (h.room.read i).2⟩
  · simpa [slot,readSaved,spills,Call.ret] using stack 0 (by decide)
  · exact stack 1 (by decide)
  · intro off bits lo hi
    unfold field
    rw [Musl.memLoad_of_memory space backing]
    apply fr.load (h.file.readAt off _ hi lo).1
    intro w hw
    rcases List.mem_append.mp hw with spill|pc
    · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp spill
      exact (h.file.apartFrame (h.separate pair.1) off _ hi lo).symm
    · obtain rfl := List.mem_singleton.mp pc
      exact (h.file.apartFrame (h.separate 2) off _ hi lo).symm

abbrev Out := CFG.Output Value KernelData Reg.count

theorem resume {c v} {a : Seek.Activation} {mid rs} (h : Entry c) (r : Live c v) (child : Child c v a.caller)
    (seek : Seek.Timer.Post a mid rs) (pos : (word mid.values 0).msb=false) :
    ∃ o, ExecWithin image 14 (block 3 Fn.__ftello_unlocked.b3 mid.values mid.store) o ∧
      c.Returns o ∧ word o.values 0=logical c (word mid.values 0) ∧ o.store=mid.store := by
  obtain ⟨frame,view,keep⟩ := exitFrame h child seek
  have file := WriteRequest.fileAccessOfSpace h.file view
  obtain ⟨w,go,wr,wx⟩ := nonnegative (child.resume r seek.1) pos
  obtain ⟨x,test,xr,xx,xc⟩ := readEnd wr file
  have front := StepsLe.blockAt lookup go (by decide : max 1 (Fn.__ftello_unlocked.counts 3).length≤2)
  have last := keep 16 64 (by decide) (by decide)
  by_cases none : field mid.store (fp c) 16 64=0
  · rw [ite_eq_left none] at test
    have route := front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__ftello_unlocked.counts 4).length≤3))
    obtain ⟨y,base,yr,yx,yc⟩ := writeBase xr file
    have actual : logical c (word mid.values 0)=word mid.values 0 := ite_eq_left (last ▸ none)
    by_cases empty : field mid.store (fp c) 56 64=0
    · rw [ite_eq_left empty] at base
      obtain ⟨o,ep,abi,val,store⟩ := finish yr frame
      exact ⟨o,((route.trans (StepsLe.blockAt lookup base (by decide : max 1 (Fn.__ftello_unlocked.counts 8).length≤3))).exec ep).mono (by decide),
        abi,val.trans (yx.trans (xx.trans (wx.trans actual.symm))),store⟩
    · rw [ite_eq_right empty] at base
      obtain ⟨z,adj,zr,ax⟩ := adjustWrite yr file yc
      have zero := h.rep.noPendingWrite (by decide) (by decide)
      rw [keep 40 64 (by decide) (by decide),keep 56 64 (by decide) (by decide),zero,BitVec.sub_self,BitVec.add_zero] at ax
      obtain ⟨o,ep,abi,val,store⟩ := finish zr frame
      exact ⟨o,(((route.trans (StepsLe.blockAt lookup base (by decide : max 1 (Fn.__ftello_unlocked.counts 8).length≤3))).trans
        (StepsLe.blockAt lookup adj (by decide : max 1 (Fn.__ftello_unlocked.counts 9).length≤4))).exec ep).mono (by decide),
        abi,val.trans (ax.trans (yx.trans (xx.trans (wx.trans actual.symm)))),store⟩
  · rw [ite_eq_right none] at test
    obtain ⟨y,adj,yr,ax⟩ := adjustRead xr file xc
    obtain ⟨o,ep,abi,val,store⟩ := finish yr frame
    refine ⟨o,(((front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__ftello_unlocked.counts 4).length≤3))).trans
      (StepsLe.blockAt lookup adj (by decide : max 1 (Fn.__ftello_unlocked.counts 5).length≤3))).exec ep).mono (by decide),abi,?_,store⟩
    rw [val,ax,xx,wx,keep 8 64 (by decide) (by decide),last,logical,ite_eq_right (last ▸ none)]

structure Ready (a : Activation) : Prop extends Entry a.caller where
  site : linked a.caller=a.snapshot
  quiet : CurrentQuiet (linked a.caller)
  handler : ∀ tid, (linked a.caller).current=some tid → ¬HandlerAt (linked a.caller) tid 0x410a6f
  kvm : NoKvm (linked a.caller)

theorem Ready.seek {a v inner} (h : Ready a) (child : Child a.caller v inner) : Seek.Timer.Ready (seekActivation inner (child.memory.trans h.site) a.desc) := by
  let c := a.caller
  change Seek.Timer.Ready ⟨inner,_⟩
  have frame := linkedFrame c
  have file := WriteRequest.fileAccessOfSpace h.file frame.space
  have keep : field (linked c) (fp c) 120 32=field c.mem (fp c) 120 32 := by
    apply frame.load (h.file.readAt 120 4 (by decide) (by decide)).1
    intro w hw
    rcases List.mem_append.mp hw with spill|pc
    · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp spill
      exact (h.file.apartFrame (h.separate pair.1) 120 4 (by decide) (by decide)).symm
    · obtain rfl := List.mem_singleton.mp pc; exact (h.file.apartFrame (h.separate 2) 120 4 (by decide) (by decide)).symm
  refine ⟨?_,?_,child.offset,.inl ?_,?_,?_,?_,?_⟩
  · change Readable inner.mem (word inner.args 7+120) 4; rw [child.file,child.memory]; exact file.readAt 120 4 (by decide) (by decide)
  · change field inner.mem (word inner.args 7) 120 32=3; rw [child.file,child.memory]; exact keep.trans h.rep.descriptor
  · change (word inner.args 2).setWidth 32=1; rw [child.mode]; rfl
  · change inner.Returnable
    exact ⟨by rw [child.stack,child.memory]; exact frame.readable (h.room.read 2),by rw [child.retGuard h.toEntry]; decide⟩
  · change CurrentQuiet inner.mem; rw [child.memory]; exact h.quiet
  · change ∀ tid, inner.mem.current=some tid → ¬HandlerAt inner.mem tid 0x410a6f
    rw [child.memory]; exact h.handler
  · change NoKvm inner.mem; rw [child.memory]; exact h.kvm

def Post (a : Activation) (o : Out) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0=logical a.caller (BitVec.ofNat 64 a.desc.file.openFile.offset) ∧
    ∃ (v : Regs) (inner : Call) (eq : inner.mem=a.snapshot) (mid : Out), Child a.caller v inner ∧
      Seek.Timer.Post (seekActivation inner eq a.desc) mid rs ∧ TimersExpired mid.store o.store

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := Post a o rs ∧ o.values[22]=a.caller.args[22]

theorem seekResult {a v inner mid rs} (h : Ready a) (child : Child a.caller v inner)
    (post : Seek.Timer.Post (seekActivation inner (child.memory.trans h.site) a.desc) mid rs) :
    word mid.values 0=BitVec.ofNat 64 a.desc.file.openFile.offset ∧ (word mid.values 0).msb=false := by
  obtain ⟨_,_,_,_,tid,args,_,_,entry,cur,_,_,_,_,mode,_,value,leave⟩ := post
  have wh : args.arg3=1 := by change args.arg3=((word inner.args 2).setWidth 32).signExtend 64 at mode; rw [mode,child.mode]; rfl
  rw [wh] at value
  have result : word mid.values 0=BitVec.ofNat 64 a.desc.file.openFile.offset := by
    rw [value]; simp only [Seek.position,↓reduceIte,seekActivation,transportOffset]
  have small := a.desc.offsetBound
  change a.desc.file.openFile.offset≤2^63-1 at small
  refine ⟨result,?_⟩
  · rw [result,BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat,decide_eq_false_iff_not]; omega
theorem budget : ∀ lim, CallsBudgetAt image "__ftello_unlocked" spec lim 47 := by
  intro lim a v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t₀,w,start₀,front,live,target,mode⟩ := enter h.toEntry []
  obtain ⟨inner,child,call⟩ := dispatch h.toEntry live target mode []
  let seek := seekActivation inner (child.memory.trans h.site) a.desc
  obtain ⟨u₀,entered₀,_⟩ := Seek.Timer.budget 0 seek _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.seek child⟩ (frames [])
  change Thread.enterFn image "__stdio_seek" inner.args inner.mem (frames [])=some u₀ at entered₀
  rw [entered₀] at call
  have prefix₀ := front.trans (StepsLe.blockAt lookup call (by decide : max 1 (Fn.__ftello_unlocked.counts 2).length≤3))
  obtain ⟨t,u',start,lifted,prefix_,dfChild⟩ := Direction.nestedPrefix (f:="__ftello_unlocked") (by decide) start₀ entered₀ prefix₀ s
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
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs acc) (23+(14+1)) acc u := by
    apply Calls.resumeOrStop (b:=14) (run K L tid nested.current nested.alone α obs acc) (atEntry ▸ nested)
    · rintro mid rs ⟨post,df⟩ _
      obtain ⟨value,pos⟩ := seekResult h child post
      obtain ⟨o,path,abi,val,mem⟩ := resume h.toEntry live child post pos
      refine ⟨_,child.retStep h.toEntry post.1 s,?_⟩
      apply CallReturn.segmentReturning path rfl s (fun loc => loc "__ftello_unlocked" _ 3 _ lookup rfl)
      intro u actual elapsed ret
      have direction : o.values[22]=a.caller.args[22] :=
        (Direction.within (f:="__ftello_unlocked") (b:=3) (by decide) (by rw [Thread.enter_of_func lookup]; rfl) path).trans (df.trans dfChild)
      exact CallsEnd.of_returnThread ret ⟨⟨abi,value ▸ val,w,inner,child.memory.trans h.site,mid,child,post,mem ▸ elapsed⟩,direction⟩ rfl
    · intro u rs stop impossible; exact impossible.elim
    · intro u rs fault impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono (by omega)

theorem contract : SatisfiesCalls image "__ftello_unlocked" spec := fun N => ⟨47,budget N⟩

end ProvableZdr.Llama2c.Musl.Stdio.Ftell.Timer

namespace ProvableZdr.Llama2c.Musl.Stdio.Ftell.Public.Timer
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Ready (a : Activation) : Prop where
  entry : Fflush.Entry a.caller
  rep : FileRep a.caller.mem (fp a.caller) .checkpoint
  ret : a.caller.Returnable
  site : prepared a.caller=a.snapshot
  quiet : CurrentQuiet a.snapshot
  handler : ∀ tid, a.snapshot.current=some tid → ¬HandlerAt a.snapshot tid 0x410a6f
  kvm : NoKvm a.snapshot

theorem Ready.core {a inner} (h : Ready a) (tail : Tail a.caller inner) : Ftell.Timer.Ready (childActivation a inner) := by
  let c := a.caller
  have fr := Fflush.pushFrame c
  have view : Memory.space inner.mem=Memory.space c.mem := tail.memory ▸ fr.space
  have pc := tail.ret h.entry h.ret
  let lift (i : Ftell.Slot) : Fflush.Slot := ⟨i.val,by have := i.isLt; omega⟩
  have addr (i : Ftell.Slot) : slot inner i=slot c (lift i) := by unfold slot; rw [tail.stack] <;> rfl
  have file : FileAccess inner.mem (fp inner) := tail.file ▸ WriteRequest.fileAccessOfSpace h.entry.file view
  have rep : FileRep inner.mem (fp inner) .checkpoint := by
    rw [tail.memory,tail.file]
    apply h.rep.ofFieldsWithFlags fr.space
    · rw [Fflush.pushedField h.entry 0 32 (by decide) (by decide)]; exact h.rep.flags
    · intro off bits hi; exact Fflush.pushedField h.entry off bits hi.2.2 hi.2.1
  have site := tail.linked.trans h.site
  refine ⟨⟨rep,file,⟨?_,?_,?_⟩,?_,?_⟩,site,?_,?_,?_⟩
  · intro i; rw [addr,tail.memory]; exact fr.readable (h.entry.room.read _)
  · intro i nz; rw [addr,tail.memory]
    apply fr.writable; apply h.entry.room.write; exact fun eq => nz (Fin.ext (congrArg (fun k : Fflush.Slot => k.val) eq))
  · intro i j ne; rw [addr,addr]; apply Apart.of_space' view
    exact h.entry.room.apart _ _ (fun eq => ne (Fin.ext (congrArg (fun k : Fflush.Slot => k.val) eq)))
  · intro i; rw [addr,tail.file]; exact Apart.of_space' view (h.entry.apart _)
  · exact ⟨by rw [tail.stack,tail.memory]; exact fr.readable h.ret.1,pc ▸ h.ret.2⟩
  · change CurrentQuiet (Ftell.linked inner); rw [site]; exact h.quiet
  · change ∀ tid, (Ftell.linked inner).current=some tid → ¬HandlerAt (Ftell.linked inner) tid 0x410a6f
    rw [site]; exact h.handler
  · change NoKvm (Ftell.linked inner); rw [site]; exact h.kvm

def Post (a : Activation) (o : Out) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0=logical a.caller (BitVec.ofNat 64 a.desc.file.openFile.offset) ∧
    ∃ inner, Tail a.caller inner ∧ Ftell.Timer.Post (childActivation a inner) o rs

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := Post a o rs ∧ o.values[22]=a.caller.args[22]

theorem finish {a inner o rs} (h : Ready a) (tail : Tail a.caller inner) (body : Ftell.Timer.Post (childActivation a inner) o rs) :
    Post a o rs := by
  have abi := body.1
  have pc := tail.ret h.entry h.ret
  refine ⟨⟨abi.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) pc),abi.2.1.trans (congrArg (·+8) tail.stack),tail.saved.trans abi.2.2⟩,?_,inner,tail,body⟩
  apply body.2.1.trans
  unfold logical; rw [tail.file,tail.memory,Fflush.pushedField h.entry 16 64 (by decide) (by decide),Fflush.pushedField h.entry 8 64 (by decide) (by decide)]

theorem budget : ∀ lim, CallsBudgetAt image "ftell" spec lim 58 := by
  intro lim a v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t₀,inner,start₀,child,go⟩ := enter h.entry h.ret []
  obtain ⟨u₀,ent₀⟩ : ∃ u₀, Thread.enterFn image "__ftello_unlocked" inner.args inner.mem []=some u₀ := by
    rw [Thread.enterFn_of_func Ftell.lookup]; exact ⟨_,rfl⟩
  obtain ⟨t,u',start,childEnt,route,dfChild⟩ :=
    Direction.tailPrefix (f:="ftell") (by decide) start₀ ent₀ (go u₀ ent₀) s
  obtain ⟨u,entered,body⟩ := Ftell.Timer.budget 0 (childActivation a inner) _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.core child⟩ s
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

theorem contract : SatisfiesCalls image "ftell" spec := fun N => ⟨58,budget N⟩

end ProvableZdr.Llama2c.Musl.Stdio.Ftell.Public.Timer
