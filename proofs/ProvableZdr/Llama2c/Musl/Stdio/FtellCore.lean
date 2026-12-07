import ProvableZdr.Llama2c.Musl.Stdio.FtellReturn
import ProvableZdr.Llama2c.Musl.Stdio.StackInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Ftell
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Activation where
  caller : Call
  snapshot : KernelData
  desc : Seek.Description snapshot

structure Ready (a : Activation) : Prop extends Entry a.caller where
  site : linked a.caller=a.snapshot
  quiet : CurrentQuiet (linked a.caller)
  handler : ∀ tid, (linked a.caller).current=some tid → ¬HandlerAt (linked a.caller) tid 0x410a6f
  kvm : NoKvm (linked a.caller)
  noTimer : NoArmedTimer (linked a.caller)

def transport {k m : KernelData} (eq : m=k) (d : Seek.Description k) : Seek.Description m := eq ▸ d

theorem transportOffset {k m : KernelData} (eq : m=k) (d : Seek.Description k) :
    (transport eq d).file.openFile.offset=d.file.openFile.offset := by cases eq; rfl

def seekActivation (inner : Call) {m} (eq : inner.mem=m) (d : Seek.Description m) : Seek.Activation :=
  ⟨inner,transport eq d⟩

theorem Ready.seek {a v inner} (h : Ready a) (child : Child a.caller v inner) : Seek.Ready (seekActivation inner (child.memory.trans h.site) a.desc) := by
  let c := a.caller
  change Seek.Ready ⟨inner,_⟩
  have frame := linkedFrame c
  have file := WriteRequest.fileAccessOfSpace h.file frame.space
  have keep : field (linked c) (fp c) 120 32=field c.mem (fp c) 120 32 := by
    apply frame.load (h.file.readAt 120 4 (by decide) (by decide)).1
    intro w hw
    rcases List.mem_append.mp hw with spill|pc
    · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp spill
      exact (h.file.apartFrame (h.separate pair.1) 120 4 (by decide) (by decide)).symm
    · obtain rfl := List.mem_singleton.mp pc; exact (h.file.apartFrame (h.separate 2) 120 4 (by decide) (by decide)).symm
  refine ⟨?_,?_,child.offset,.inl ?_,?_,?_,?_,?_,?_⟩
  · change Readable inner.mem (word inner.args 7+120) 4; rw [child.file,child.memory]; exact file.readAt 120 4 (by decide) (by decide)
  · change field inner.mem (word inner.args 7) 120 32=3; rw [child.file,child.memory]; exact keep.trans h.rep.descriptor
  · change (word inner.args 2).setWidth 32=1; rw [child.mode]; rfl
  · change inner.Returnable
    exact ⟨by rw [child.stack,child.memory]; exact frame.readable (h.room.read 2),by rw [child.retGuard h.toEntry]; decide⟩
  · change CurrentQuiet inner.mem; rw [child.memory]; exact h.quiet
  · change ∀ tid, inner.mem.current=some tid → ¬HandlerAt inner.mem tid 0x410a6f
    rw [child.memory]; exact h.handler
  · change NoKvm inner.mem; rw [child.memory]; exact h.kvm
  · change NoArmedTimer inner.mem; rw [child.memory]; exact h.noTimer

def Post (a : Activation) (o : Out) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0=logical a.caller (BitVec.ofNat 64 a.desc.file.openFile.offset) ∧
    NoArmedTimer o.store ∧ ∃ (v : Regs) (inner : Call) (eq : inner.mem=a.snapshot) (mid : Out), Child a.caller v inner ∧
      Seek.Post (seekActivation inner eq a.desc) mid rs ∧ o.store=mid.store

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := Post a o rs ∧ o.values[22]=a.caller.args[22]

theorem seekResult {a v inner mid rs} (h : Ready a) (child : Child a.caller v inner)
    (post : Seek.Post (seekActivation inner (child.memory.trans h.site) a.desc) mid rs) :
    word mid.values 0=BitVec.ofNat 64 a.desc.file.openFile.offset ∧ (word mid.values 0).msb=false ∧ NoArmedTimer mid.store := by
  obtain ⟨_,_,_,_,tid,args,entry,cur,_,_,_,_,mode,_,value,leave⟩ := post
  have wh : args.arg3=1 := by change args.arg3=((word inner.args 2).setWidth 32).signExtend 64 at mode; rw [mode,child.mode]; rfl
  rw [wh] at value leave
  have result : word mid.values 0=BitVec.ofNat 64 a.desc.file.openFile.offset := by
    rw [value]; simp only [Seek.position,↓reduceIte,seekActivation,transportOffset]
  have small := a.desc.offsetBound
  change a.desc.file.openFile.offset≤2^63-1 at small
  refine ⟨result,?_,?_⟩
  · rw [result,BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat,decide_eq_false_iff_not]; omega
  · apply leave.noArmedTimer
    simp only [Seek.resulting,↓reduceIte]
    exact entry.noArmedTimer (h.seek child).noTimer

theorem budget : ∀ lim, CallsBudgetAt image "__ftello_unlocked" spec lim 47 := by
  intro lim a v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t₀,w,start₀,front,live,target,mode⟩ := enter h.toEntry []
  obtain ⟨inner,child,call⟩ := dispatch h.toEntry live target mode []
  let seek := seekActivation inner (child.memory.trans h.site) a.desc
  obtain ⟨u₀,entered₀,_⟩ := Seek.budget 0 seek _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.seek child⟩ (frames [])
  change Thread.enterFn image "__stdio_seek" inner.args inner.mem (frames [])=some u₀ at entered₀
  rw [entered₀] at call
  have prefix₀ := front.trans (StepsLe.blockAt lookup call (by decide : max 1 (Fn.__ftello_unlocked.counts 2).length≤3))
  obtain ⟨t,u',start,lifted,prefix_,dfChild⟩ := Direction.nestedPrefix (f:="__ftello_unlocked") (by decide) start₀ entered₀ prefix₀ s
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
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs acc) (23+(14+1)) acc u := by
    apply Calls.resumeOrStop (b:=14) (run K L tid nested.current nested.alone α obs acc) (atEntry ▸ nested)
    · rintro mid rs ⟨post,df⟩ _
      obtain ⟨value,pos,nt⟩ := seekResult h child post
      obtain ⟨o,path,abi,val,mem⟩ := resume h.toEntry live child post pos
      refine ⟨_,child.retStep h.toEntry post.1 s,?_⟩
      apply CallReturn.segment path rfl s nt (fun loc => loc "__ftello_unlocked" _ 3 _ lookup rfl)
      intro u ret
      have direction : o.values[22]=a.caller.args[22] :=
        (Direction.within (f:="__ftello_unlocked") (b:=3) (by decide) (by rw [Thread.enter_of_func lookup]; rfl) path).trans (df.trans dfChild)
      exact CallsEnd.of_returnThread ret ⟨⟨abi,value ▸ val,mem ▸ nt,w,inner,child.memory.trans h.site,mid,child,post,mem⟩,direction⟩ rfl
    · intro u rs stop impossible; exact impossible.elim
    · intro u rs fault impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono (by omega)

theorem contract : SatisfiesCalls image "__ftello_unlocked" spec := fun N => ⟨47,budget N⟩

theorem Post.preserve {a o rs s H files phase} (p : Post a o rs)
    (inv : StdioInv s (FileHeap.owns H) files phase a.caller.mem) (away : StackApart a.caller.mem files (writes a.caller)) :
    StdioInv s (FileHeap.owns H) files phase o.store := by
  obtain ⟨_,_,_,v,inner,eq,mid,child,seek,mem⟩ := p
  rw [mem]; apply Seek.preserve seek
  exact child.memory ▸ inv.afterStack (linkedFrame a.caller) away

end ProvableZdr.Llama2c.Musl.Stdio.Ftell
