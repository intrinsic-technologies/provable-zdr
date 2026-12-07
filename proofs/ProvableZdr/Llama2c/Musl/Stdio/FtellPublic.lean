import ProvableZdr.Llama2c.Musl.Stdio.FtellWrapper
import ProvableZdr.Llama2c.Musl.Stdio.FtellCore

namespace ProvableZdr.Llama2c.Musl.Stdio.Ftell.Public
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def prepared (c : Call) := Ftell.linked {c with mem := Fflush.pushed c}

structure Ready (a : Activation) : Prop where
  entry : Fflush.Entry a.caller
  rep : FileRep a.caller.mem (fp a.caller) .checkpoint
  ret : a.caller.Returnable
  site : prepared a.caller=a.snapshot
  quiet : CurrentQuiet a.snapshot
  handler : ∀ tid, a.snapshot.current=some tid → ¬HandlerAt a.snapshot tid 0x410a6f
  kvm : NoKvm a.snapshot
  noTimer : NoArmedTimer a.snapshot

abbrev childActivation (a : Activation) (inner : Call) : Activation := ⟨inner,a.snapshot,a.desc⟩

theorem Tail.ret {c inner} (tail : Tail c inner) (h : Fflush.Entry c) (ret : c.Returnable) : inner.ret=c.ret := by
  unfold Call.ret; rw [tail.stack,tail.memory]
  simpa [slot,readSaved,Fflush.spills] using (Fflush.ExitFrame.pushed h ret).saved 0 (by decide)

theorem Tail.linked {c inner} (tail : Tail c inner) : Ftell.linked inner=prepared c := by
  unfold prepared Ftell.linked Ftell.pushed Ftell.spills save Ftell.seekSlot slot
  simp only [tail.memory,tail.stack,tail.saved.1]; rfl

theorem Ready.core {a inner} (h : Ready a) (tail : Tail a.caller inner) : Ftell.Ready (childActivation a inner) := by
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
  refine ⟨⟨rep,file,⟨?_,?_,?_⟩,?_,?_⟩,site,?_,?_,?_,?_⟩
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
  · change NoArmedTimer (Ftell.linked inner); rw [site]; exact h.noTimer

def Post (a : Activation) (o : Out) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0=logical a.caller (BitVec.ofNat 64 a.desc.file.openFile.offset) ∧
    ∃ inner, Tail a.caller inner ∧ Ftell.Post (childActivation a inner) o rs

def spec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := Post a o rs ∧ o.values[22]=a.caller.args[22]

theorem finish {a inner o rs} (h : Ready a) (tail : Tail a.caller inner) (body : Ftell.Post (childActivation a inner) o rs) :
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
  obtain ⟨u,entered,body⟩ := Ftell.budget 0 (childActivation a inner) _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.core child⟩ s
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

theorem Post.preserve {a o rs s H files phase} (post : Post a o rs)
    (inv : StdioInv s (FileHeap.owns H) files phase a.caller.mem)
    (away : StackApart a.caller.mem files (ranges a.caller (Fflush.spills a.caller))) :
    StdioInv s (FileHeap.owns H) files phase o.store := by
  obtain ⟨_,_,inner,tail,body⟩ := post
  apply body.preserve (tail.memory ▸ inv.afterStack (Fflush.pushFrame a.caller) away)
  apply away.restrict (tail.memory ▸ (Fflush.pushFrame a.caller).space)
  intro w hw
  simp only [writes,ranges,Ftell.spills,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · apply List.mem_map.mpr; refine ⟨(1,word a.caller.args 12),.head _,?_⟩
    change (slot a.caller (1 : Fflush.Slot),8)=(slot inner (1 : Ftell.Slot),8)
    unfold slot; rw [tail.stack] <;> rfl
  · apply List.mem_map.mpr; refine ⟨(2,word a.caller.args 5),.tail _ (.head _),?_⟩
    change (slot a.caller (2 : Fflush.Slot),8)=(slot inner (2 : Ftell.Slot),8)
    unfold slot; rw [tail.stack] <;> rfl

end ProvableZdr.Llama2c.Musl.Stdio.Ftell.Public
